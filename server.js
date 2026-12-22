'use strict';
/**
 * Foot Arcade : serveur multijoueur autoritaire (Node >= 18, dépendance unique : ws).
 *   npm install && npm start      (PORT, ALLOWED_ORIGINS et GRACE_SECONDS sont optionnels)
 * S'il y a un index.html dans le même dossier, le serveur le sert aussi à la racine.
 * Toute modification de la physique doit être reportée à l'identique dans index.html.
 */
const http = require('http');
const fs = require('fs');
const path = require('path');
const crypto = require('crypto');
const { performance } = require('perf_hooks');
const { WebSocketServer } = require('ws');

/* ═══════════ SIMULATION PARTAGÉE (bloc identique dans index.html et server.js) ═══════════ */
const Sim = (() => {
  const W = 1050, H = 680, PR = 15, BR = 8, GOAL_H = 190, GOAL_D = 38, POST_R = 6;
  const GT = H / 2 - GOAL_H / 2, GB = H / 2 + GOAL_H / 2;
  const RUN = 190, SPRINT = 275, CIRCLE = 92;
  const B = { PASS: 1, SHOOT: 2, TACKLE: 4, SWITCH: 8, SPRINT: 16 };
  const DIFF = {
    easy:   { speed: 0.80, react: 0.55, tackle: 0.22, err: 2.2,  gkSpeed: 200, gkReact: 0.30, guess: 0.25, dive: 130 },
    normal: { speed: 0.92, react: 0.30, tackle: 0.50, err: 1.3,  gkSpeed: 250, gkReact: 0.18, guess: 0.40, dive: 190 },
    hard:   { speed: 1.00, react: 0.14, tackle: 0.85, err: 0.75, gkSpeed: 305, gkReact: 0.09, guess: 0.55, dive: 265 }
  };
  const HOME = [[0.04, 0.5], [0.2, 0.5], [0.34, 0.18], [0.34, 0.82], [0.47, 0.5]];
  const NONE = { x: 0, y: 0, h: 0, p: 0, r: 0 };

  const clamp = (v, a, b) => (v < a ? a : v > b ? b : v);
  const dist = (a, b) => Math.hypot(a.x - b.x, a.y - b.y);
  const dirOf = t => (t === 0 ? 1 : -1);
  const goalX = t => (t === 0 ? W : 0);
  const ownX = t => (t === 0 ? 0 : W);
  const home = (t, r) => (t === 0
    ? { x: HOME[r][0] * W, y: HOME[r][1] * H }
    : { x: (1 - HOME[r][0]) * W, y: (1 - HOME[r][1]) * H });
  const diffFor = (s, t) => DIFF[s.humans[t] ? 'normal' : s.diff] || DIFF.normal;
  const emit = (s, type, v) => s.events.push(v === undefined ? [type] : [type, v]);

  function resetPlayer(p) {
    p.vx = p.vy = 0;
    p.tackleT = p.tackleCd = p.stunT = p.recoverT = p.kickCd = p.press = p.holdT = 0;
    p.stamina = 1; p.fx = dirOf(p.team); p.fy = 0;
  }

  function create(opt = {}) {
    const s = {
      mode: opt.mode || 'match', duration: opt.duration || 120, time: opt.duration || 120,
      humans: opt.humans || [true, false], diff: DIFF[opt.diff] ? opt.diff : 'normal',
      score: [0, 0], players: [], ball: null, active: [4, 9], charge: [-1, -1],
      phase: 'kickoff', t: 1.6, kickTeam: opt.kickTeam ? 1 : 0, kickHold: false, holdT: 0,
      events: [], so: null
    };
    for (let i = 0; i < 10; i++) {
      const team = i < 5 ? 0 : 1, role = i % 5;
      const p = { x: 0, y: 0, team, role, num: [1, 4, 7, 11, 9][role], off: false, think: Math.random() * 0.3 };
      resetPlayer(p);
      s.players.push(p);
    }
    if (s.mode === 'training') {
      s.players.forEach(p => { p.off = p.team === 1 && p.role > 1; });
      resetTraining(s);
    } else if (s.mode === 'shootout') {
      s.so = { max: 5, n: 0, goals: 0, marks: [], aim: H / 2, target: H / 2 };
      s.players.forEach((p, i) => { p.off = i !== 4 && i !== 5; });
      setupShot(s);
    } else setupKickoff(s);
    return s;
  }

  function newBall(x, y, owner) {
    return { x, y, vx: 0, vy: 0, owner, last: owner, age: 9, immune: 0.5, target: -1 };
  }

  function setupKickoff(s) {
    const k = s.kickTeam;
    s.players.forEach(p => {
      resetPlayer(p);
      const h = home(p.team, p.role);
      p.x = h.x; p.y = h.y;
      if (p.role === 4) {
        p.y = H / 2;
        p.x = p.team === k ? W / 2 - dirOf(k) * (PR + BR - 2) : W / 2 - dirOf(p.team) * (CIRCLE + 22);
      }
    });
    s.ball = newBall(W / 2, H / 2, k === 0 ? 4 : 9);
    s.active = [4, 9]; s.charge = [-1, -1];
    s.phase = 'kickoff'; s.t = 1.6; s.kickHold = true; s.holdT = 0;
  }

  function resetTraining(s) {
    s.players.forEach(p => {
      resetPlayer(p);
      const h = home(p.team, p.role);
      p.x = p.team === 0 && p.role > 1 ? h.x + 170 : h.x; p.y = h.y;
    });
    const a = s.players[4];
    a.x = W * 0.56; a.y = H * (0.3 + Math.random() * 0.4);
    s.ball = newBall(a.x + PR + BR - 2, a.y, 4);
    s.active = [4, 6]; s.charge = [-1, -1];
    s.phase = 'play'; s.t = 0; s.kickHold = false;
  }

  /* ── Déplacement (aussi utilisé par la prédiction côté client) ── */
  function move(p, ix, iy, sprint, has, dt, mult) {
    let m = Math.hypot(ix, iy);
    if (m > 1) { ix /= m; iy /= m; m = 1; }
    if (p.stunT > 0) { ix = iy = m = 0; }
    if (p.tackleT > 0) {
      p.x += p.vx * dt; p.y += p.vy * dt;
    } else {
      let speed = RUN;
      if (sprint && m > 0.1 && p.stamina > 0.03) {
        speed = SPRINT; p.stamina = Math.max(0, p.stamina - dt * 0.28);
      } else p.stamina = Math.min(1, p.stamina + dt * (sprint ? 0.04 : 0.16));
      if (has) speed *= 0.9;
      if (p.recoverT > 0) speed *= 0.45;
      speed *= mult;
      const a = Math.min(1, dt * 14);
      p.vx += (ix * speed - p.vx) * a; p.vy += (iy * speed - p.vy) * a;
      p.x += p.vx * dt; p.y += p.vy * dt;
      if (m > 0.15) { p.fx = ix / m; p.fy = iy / m; }
    }
    p.x = clamp(p.x, PR, W - PR); p.y = clamp(p.y, PR, H - PR);
  }

  function nearest(s, t, pt, exclude = -1) {
    let best = t * 5 + 4, bd = Infinity;
    s.players.forEach((p, i) => {
      if (p.team !== t || p.off || p.role === 0 || i === exclude) return;
      const d = dist(p, pt);
      if (d < bd) { bd = d; best = i; }
    });
    return best;
  }

  function setOwner(s, i) {
    const b = s.ball, p = s.players[i];
    const prevTeam = b.last >= 0 ? s.players[b.last].team : -1;
    b.owner = i; b.last = i; b.immune = 0.35; b.target = -1; p.holdT = 0;
    for (let t = 0; t < 2; t++) if (s.active[t] !== i) s.charge[t] = -1;
    if (s.humans[p.team]) s.active[p.team] = i;
    const o = 1 - p.team;
    if (s.humans[o] && prevTeam !== p.team) s.active[o] = nearest(s, o, b);
  }

  function kick(s, i, vx, vy) {
    const b = s.ball, p = s.players[i], n = Math.hypot(vx, vy) || 1;
    p.fx = vx / n; p.fy = vy / n;
    b.x = p.x + p.fx * (PR + BR); b.y = p.y + p.fy * (PR + BR);
    b.vx = vx; b.vy = vy; b.owner = -1; b.last = i; b.age = 0; b.target = -1;
    p.kickCd = 0.4; s.kickHold = false;
  }

  function laneBlocked(s, a, c, team) {
    const dx = c.x - a.x, dy = c.y - a.y, l2 = dx * dx + dy * dy || 1;
    return s.players.some(q => {
      if (q.team === team || q.off) return false;
      const u = clamp(((q.x - a.x) * dx + (q.y - a.y) * dy) / l2, 0, 1);
      return Math.hypot(q.x - a.x - dx * u, q.y - a.y - dy * u) < 30;
    });
  }

  function doPass(s, i, ix, iy) {
    const p = s.players[i];
    let ax = ix, ay = iy;
    if (Math.hypot(ax, ay) < 0.2) { ax = p.fx; ay = p.fy; }
    const an = Math.hypot(ax, ay) || 1; ax /= an; ay /= an;
    let best = -1, bs = -Infinity;
    s.players.forEach((q, j) => {
      if (j === i || q.team !== p.team || q.off) return;
      const d = dist(p, q) || 1;
      let sc = 2.2 * ((q.x - p.x) * ax + (q.y - p.y) * ay) / d - d / 800;
      if (laneBlocked(s, p, q, p.team)) sc -= 0.7;
      if (q.role === 0) sc -= 0.9;
      if (d < 60) sc -= 0.5;
      if (sc > bs) { bs = sc; best = j; }
    });
    emit(s, 'pass');
    if (best < 0) { kick(s, i, ax * 450, ay * 450); return; }
    const q = s.players[best];
    const lead = clamp(dist(p, q) / 600, 0, 0.45);
    const dx = q.x + q.vx * lead - p.x, dy = q.y + q.vy * lead - p.y, d = Math.hypot(dx, dy) || 1;
    const v = clamp(d * 0.95 + 240, 300, 820);
    kick(s, i, dx / d * v, dy / d * v);
    s.ball.target = best;
    if (s.humans[p.team]) s.active[p.team] = best;
  }

  function doShoot(s, i, c, iy, errMul) {
    const p = s.players[i], gx = goalX(p.team), gk = s.players[p.team === 0 ? 5 : 0];
    const ty = Math.abs(iy) > 0.3
      ? H / 2 + Math.sign(iy) * (GOAL_H / 2 - 22) * Math.min(1, Math.abs(iy) * 1.2)
      : H / 2 + (gk.y > H / 2 ? -1 : 1) * (GOAL_H / 2 - 34);
    let dx = gx - p.x, dy = ty - p.y;
    if (p.fx * dirOf(p.team) < -0.35) { dx = p.fx; dy = p.fy; } // dos au but : dégagement
    const a = Math.atan2(dy, dx) + (Math.random() - 0.5) * (0.05 + c * c * c * 0.2) * errMul;
    const v = 500 + 480 * c;
    kick(s, i, Math.cos(a) * v, Math.sin(a) * v);
    emit(s, 'shot');
  }

  function tackle(s, i, ix, iy) {
    const p = s.players[i], b = s.ball;
    if (p.tackleCd > 0 || p.stunT > 0 || p.role === 0 || b.owner === i) return;
    let dx = ix, dy = iy;
    if (Math.hypot(dx, dy) < 0.2) { dx = b.x - p.x; dy = b.y - p.y; }
    const n = Math.hypot(dx, dy) || 1;
    p.fx = dx / n; p.fy = dy / n;
    p.vx = p.fx * 370; p.vy = p.fy * 370;
    p.tackleT = 0.2; p.tackleCd = 0.9;
    emit(s, 'tackle');
  }

  /* ── Joueur contrôlé par un humain ── */
  function human(s, t, inp, dt) {
    const b = s.ball;
    const owner = b.owner >= 0 ? s.players[b.owner] : null;
    const ours = owner && owner.team === t;
    if (ours) s.active[t] = b.owner;
    else if (s.players[s.active[t]].role === 0) s.active[t] = nearest(s, t, b);

    if ((inp.p & B.SWITCH) && !ours || (inp.p & B.PASS) && !ours) {
      s.active[t] = nearest(s, t, b, s.active[t]);
      s.charge[t] = -1;
    }
    const i = s.active[t], p = s.players[i];
    if ((inp.p & B.PASS) && b.owner === i) { doPass(s, i, inp.x, inp.y); s.charge[t] = -1; }
    if (inp.p & B.SHOOT) {
      if (b.owner === i) s.charge[t] = 0;
      else tackle(s, i, inp.x, inp.y);
    }
    if (inp.p & B.TACKLE) tackle(s, i, inp.x, inp.y);
    if (s.charge[t] >= 0) {
      if (b.owner !== i) s.charge[t] = -1;
      else {
        s.charge[t] = Math.min(1, s.charge[t] + dt / 0.85);
        if ((inp.r & B.SHOOT) || !(inp.h & B.SHOOT)) {
          doShoot(s, i, Math.max(0.15, s.charge[t]), inp.y, 1);
          s.charge[t] = -1;
        }
      }
    }
    // Le joueur actif après la passe peut avoir changé
    const j = s.active[t], q = s.players[j];
    if (q.role === 0) return;
    let ix = inp.x, iy = inp.y;
    if (!ix && !iy && b.owner < 0 && b.target === j) { // aide à la réception
      const d = dist(q, b) || 1;
      ix = (b.x - q.x) / d * 0.8; iy = (b.y - q.y) / d * 0.8;
    }
    move(q, ix, iy, !!(inp.h & B.SPRINT), b.owner === j, dt, 1);
  }

  /* ── IA des joueurs de champ ── */
  function aiPlayer(s, i, dt) {
    const p = s.players[i], b = s.ball, t = p.team, d = dirOf(t);
    const D = s.mode === 'training' && t === 1 ? DIFF.easy : diffFor(s, t);
    p.think -= dt;
    const decide = p.think <= 0;
    if (decide) p.think = D.react * (0.7 + Math.random() * 0.6);

    if (b.owner === i) {
      p.holdT += dt;
      const gx = goalX(t), gd = Math.hypot(gx - p.x, H / 2 - p.y);
      let od = Infinity, opp = null;
      s.players.forEach(q => { if (q.team !== t && !q.off && dist(p, q) < od) { od = dist(p, q); opp = q; } });
      if (decide && p.holdT > D.react * 0.8) {
        if (gd < 300 && Math.abs(p.x - gx) > 45 && Math.abs(p.y - H / 2) < 240 && (gd < 210 || Math.random() < 0.6)) {
          doShoot(s, i, 0.35 + Math.random() * 0.45, 0, D.err); return;
        }
        if ((od < 75 && Math.random() < 0.65) || (p.holdT > 2.2 && Math.random() < 0.6)) { doPass(s, i, d, 0); return; }
      }
      let ax = gx - p.x, ay = H / 2 - p.y;
      const n = Math.hypot(ax, ay) || 1; ax /= n; ay /= n;
      if (opp && od < 95) {
        const ox = p.x - opp.x, oy = p.y - opp.y, on = Math.hypot(ox, oy) || 1;
        ax += ox / on * 0.8; ay += oy / on * 1.1;
      }
      if (p.y < 55) ay += 0.9;
      if (p.y > H - 55) ay -= 0.9;
      const m = Math.hypot(ax, ay) || 1;
      move(p, ax / m, ay / m, od < 130 && p.stamina > 0.4, true, dt, D.speed);
      return;
    }

    const owner = b.owner >= 0 ? s.players[b.owner] : null;
    const h = home(t, p.role);
    let tx, ty, sprint = false;
    if (owner && owner.team === t) {
      tx = h.x + (b.x - W / 2) * 0.6 + d * (p.role === 1 ? 60 : 160);
      ty = h.y + (b.y - H / 2) * 0.2;
    } else {
      const mine = dist(p, b);
      let rank = 0;
      s.players.forEach((q, j) => { if (j !== i && q.team === t && !q.off && q.role !== 0 && dist(q, b) < mine) rank++; });
      if (b.target === i || (rank === 0 && !(owner && owner.role === 0))) {
        tx = b.x + (owner ? 0 : b.vx * 0.25); ty = b.y + (owner ? 0 : b.vy * 0.25);
        sprint = mine > 90 && p.stamina > 0.3 && D.speed > 0.85;
        if (owner && decide && dist(p, owner) < 48 && Math.random() < D.tackle) tackle(s, i, b.x - p.x, b.y - p.y);
      } else if (rank === 1) {
        tx = b.x + (ownX(t) - b.x) * 0.3; ty = b.y + (H / 2 - b.y) * 0.3;
      } else {
        tx = h.x + (b.x - W / 2) * 0.55; ty = h.y + (b.y - H / 2) * 0.35;
      }
    }
    tx = clamp(tx, 30, W - 30); ty = clamp(ty, 30, H - 30);
    const dx = tx - p.x, dy = ty - p.y, dd = Math.hypot(dx, dy);
    if (dd < 6) {
      move(p, 0, 0, false, false, dt, 1);
      const n = dist(p, b) || 1;
      p.fx = (b.x - p.x) / n; p.fy = (b.y - p.y) / n;
    } else {
      const k = Math.min(1, dd / 40) / dd;
      move(p, dx * k, dy * k, sprint, false, dt, D.speed);
    }
  }

  /* ── Gardien ── */
  function keeper(s, i, dt) {
    const p = s.players[i], b = s.ball, t = p.team, d = dirOf(t), gx = ownX(t), D = diffFor(s, t);
    if (b.owner === i) {
      p.holdT += dt; p.vx = p.vy = 0; p.fx = d; p.fy = 0;
      if (p.holdT > (s.humans[t] ? 2.5 : 1.1)) doPass(s, i, d, Math.random() - 0.5);
      return;
    }
    let tx = gx + d * 26, ty = clamp(H / 2 + (b.y - H / 2) * 0.75, GT + 18, GB - 18), speed = D.gkSpeed * 0.75;
    const bd = Math.abs(b.x - gx);
    if (b.owner < 0 && b.vx * d < -130 && b.age > D.gkReact && bd < 520) {
      const time = (tx - b.x) / b.vx;
      if (time > 0) { ty = clamp(b.y + b.vy * time, GT - 10, GB + 10); speed = D.gkSpeed; }
    } else if (b.owner < 0 && bd < 150 && Math.abs(b.y - H / 2) < 170 && Math.hypot(b.vx, b.vy) < 250) {
      tx = b.x; ty = b.y; speed = D.gkSpeed;
    } else if (b.owner >= 0 && s.players[b.owner].team !== t && bd < 210) tx = gx + d * 52;
    const dx = tx - p.x, dy = ty - p.y, dd = Math.hypot(dx, dy);
    const stepLen = Math.min(dd, speed * dt);
    if (dd > 0.5) {
      p.vx = dx / dd * stepLen / dt; p.vy = dy / dd * stepLen / dt;
      p.x += dx / dd * stepLen; p.y += dy / dd * stepLen;
    } else p.vx = p.vy = 0;
    p.x = t === 0 ? clamp(p.x, PR, 150) : clamp(p.x, W - 150, W - PR);
    const n = dist(p, b) || 1;
    p.fx = (b.x - p.x) / n; p.fy = (b.y - p.y) / n;
  }

  function walls(s) {
    const b = s.ball;
    for (const px of [0, W]) for (const py of [GT, GB]) {
      const dx = b.x - px, dy = b.y - py, d = Math.hypot(dx, dy);
      if (d > 0 && d < BR + POST_R) {
        const nx = dx / d, ny = dy / d, dot = b.vx * nx + b.vy * ny;
        b.x = px + nx * (BR + POST_R); b.y = py + ny * (BR + POST_R);
        if (dot < 0 && b.owner < 0) {
          b.vx -= 1.8 * dot * nx; b.vy -= 1.8 * dot * ny;
          if (dot < -120) emit(s, 'post');
        }
      }
    }
    if (b.y < BR) { b.y = BR; b.vy = Math.abs(b.vy) * 0.75; }
    if (b.y > H - BR) { b.y = H - BR; b.vy = -Math.abs(b.vy) * 0.75; }
    if (b.x < 0 || b.x > W) { // dans le filet
      b.y = clamp(b.y, GT + BR, GB - BR);
      if (b.x < -GOAL_D + BR) { b.x = -GOAL_D + BR; b.vx = 0; b.vy *= 0.5; }
      if (b.x > W + GOAL_D - BR) { b.x = W + GOAL_D - BR; b.vx = 0; b.vy *= 0.5; }
    } else if (!(b.y > GT && b.y < GB)) {
      if (b.x < BR) { b.x = BR; b.vx = Math.abs(b.vx) * 0.75; }
      if (b.x > W - BR) { b.x = W - BR; b.vx = -Math.abs(b.vx) * 0.75; }
    }
  }

  function roll(b, dt, k) {
    b.x += b.vx * dt; b.y += b.vy * dt;
    const sp = Math.hypot(b.vx, b.vy);
    if (sp > 0) {
      const ns = Math.max(0, sp * Math.exp(-k * dt) - 15 * dt);
      b.vx *= ns / sp; b.vy *= ns / sp;
    }
  }

  function ballStep(s, dt) {
    const b = s.ball;
    b.age += dt;
    if (b.immune > 0) b.immune -= dt;
    if (b.owner >= 0) {
      const o = s.players[b.owner], a = Math.min(1, dt * 22);
      b.x += (o.x + o.fx * (PR + BR - 2) - b.x) * a;
      b.y += (o.y + o.fy * (PR + BR - 2) - b.y) * a;
      b.vx = o.vx; b.vy = o.vy;
      if (o.role !== 0 && b.immune <= 0) {
        for (let j = 0; j < 10; j++) {
          const q = s.players[j];
          if (q.team === o.team || q.off || q.stunT > 0 || q.kickCd > 0) continue;
          if (dist(q, b) < PR + BR - 2) {
            q.press += dt;
            if (q.press > 0.22) { q.press = 0; o.kickCd = 0.45; setOwner(s, j); break; }
          } else q.press = 0;
        }
      }
    } else {
      roll(b, dt, 0.95);
      let best = -1, bd = Infinity;
      s.players.forEach((q, j) => {
        if (q.off || q.stunT > 0 || q.kickCd > 0) return;
        const d = dist(q, b);
        if (d < PR + BR + (q.role === 0 ? 9 : 3) && d < bd) { bd = d; best = j; }
      });
      if (best >= 0) {
        const q = s.players[best], sp = Math.hypot(b.vx, b.vy), rel = Math.hypot(b.vx - q.vx, b.vy - q.vy);
        const nx = (b.x - q.x) / (bd || 1), ny = (b.y - q.y) / (bd || 1);
        if (q.role === 0) {
          if (rel < 330 + diffFor(s, q.team).gkSpeed) {
            setOwner(s, best);
            if (sp > 260) emit(s, 'save');
          } else { // parade repoussée
            b.vx = dirOf(q.team) * Math.abs(b.vx) * 0.45 + nx * 80;
            b.vy = ny * sp * 0.35 + (b.y > q.y ? 150 : -150);
            q.kickCd = 0.35; b.last = best; b.age = 0;
            emit(s, 'save');
          }
        } else if (rel < 640) setOwner(s, best);
        else {
          const dot = b.vx * nx + b.vy * ny;
          if (dot < 0) { b.vx = (b.vx - 2 * dot * nx) * 0.45; b.vy = (b.vy - 2 * dot * ny) * 0.45; }
          q.kickCd = 0.15; b.last = best;
        }
      }
    }
    walls(s);
  }

  function goal(s, team) {
    s.score[team]++;
    s.phase = 'goal'; s.t = 2.6; s.kickTeam = 1 - team; s.charge = [-1, -1];
    s.ball.owner = -1; s.ball.vx *= 0.5; s.ball.vy *= 0.5;
    emit(s, 'goal', team);
  }

  function step(s, inputs, dt) {
    s.events = [];
    if (s.phase === 'end') return s.events;
    if (s.mode === 'shootout') { stepShootout(s, inputs[0] || NONE, dt); return s.events; }

    if (s.phase === 'kickoff') {
      s.t -= dt;
      if (s.t <= 0) { s.phase = 'play'; emit(s, 'whistle'); }
      return s.events;
    }
    if (s.phase === 'goal') {
      s.t -= dt;
      roll(s.ball, dt, 3); walls(s);
      if (s.t <= 0) {
        if (s.mode === 'match' && s.time <= 0) { s.phase = 'end'; emit(s, 'end'); }
        else if (s.mode === 'training') resetTraining(s);
        else setupKickoff(s);
      }
      return s.events;
    }

    for (const p of s.players) {
      if (p.tackleT > 0) {
        p.tackleT -= dt;
        if (p.tackleT <= 0) { p.tackleT = 0; p.recoverT = 0.35; }
      }
      p.tackleCd -= dt; p.stunT -= dt; p.recoverT -= dt; p.kickCd -= dt;
    }
    for (let t = 0; t < 2; t++) if (s.humans[t]) human(s, t, inputs[t] || NONE, dt);
    s.players.forEach((p, i) => {
      if (p.off) return;
      if (p.role === 0) keeper(s, i, dt);
      else if (!(s.humans[p.team] && s.active[p.team] === i)) aiPlayer(s, i, dt);
    });

    // Tacles
    const b = s.ball;
    s.players.forEach((p, i) => {
      if (p.off || p.tackleT <= 0 || b.owner === i || dist(p, b) >= PR + BR + 8) return;
      const o = b.owner >= 0 ? s.players[b.owner] : null;
      if (o && (o.team === p.team || o.role === 0)) return;
      if (o) { o.stunT = 0.45; o.kickCd = 0.5; o.vx = o.vy = 0; }
      p.tackleT = 0; p.vx *= 0.3; p.vy *= 0.3;
      if (Math.random() < 0.75) setOwner(s, i);
      else { b.owner = -1; b.last = i; b.vx = p.fx * 260; b.vy = p.fy * 260; p.kickCd = 0.15; }
    });

    // Collisions entre joueurs
    for (let i = 0; i < 10; i++) for (let j = i + 1; j < 10; j++) {
      const a = s.players[i], c = s.players[j];
      if (a.off || c.off) continue;
      const dx = c.x - a.x, dy = c.y - a.y, d = Math.hypot(dx, dy), min = PR * 1.8;
      if (d > 0 && d < min) {
        const k = (min - d) / d / 2;
        a.x -= dx * k; a.y -= dy * k; c.x += dx * k; c.y += dy * k;
      }
    }

    // Engagement : l'adversaire reste hors du rond central
    if (s.kickHold) {
      s.holdT += dt;
      for (const p of s.players) {
        if (p.team === s.kickTeam) continue;
        const dx = p.x - W / 2, dy = p.y - H / 2, d = Math.hypot(dx, dy) || 1;
        if (d < CIRCLE + PR) { p.x = W / 2 + dx / d * (CIRCLE + PR); p.y = H / 2 + dy / d * (CIRCLE + PR); }
      }
      if (s.holdT > 3.5 || Math.hypot(b.x - W / 2, b.y - H / 2) > 60) s.kickHold = false;
    }

    ballStep(s, dt);
    if (b.x < -BR || b.x > W + BR) goal(s, b.x < 0 ? 1 : 0);
    else if (s.mode === 'training') {
      if (b.owner === 5) { s.t += dt; if (s.t > 1) resetTraining(s); }
    } else if (s.mode === 'match') {
      s.time -= dt;
      if (s.time <= 0) { s.time = 0; s.phase = 'end'; emit(s, 'end'); }
    }
    return s.events;
  }

  /* ── Tirs au but ── */
  function setupShot(s) {
    const a = s.players[4], k = s.players[5];
    resetPlayer(a); resetPlayer(k);
    a.x = W - 222; a.y = H / 2; k.x = W - 18; k.y = H / 2; k.fx = -1;
    s.ball = newBall(W - 195, H / 2, -1);
    s.so.aim = H / 2; s.charge = [-1, -1]; s.active = [4, 9]; s.phase = 'aim'; s.t = 0;
  }

  function endShot(s, result) {
    const so = s.so;
    so.n++; so.marks.push(result);
    if (result === 'goal') { so.goals++; s.score[0]++; emit(s, 'goal', 0); }
    else { emit(s, result === 'save' ? 'save' : 'miss'); }
    s.phase = 'result'; s.t = 1.6;
  }

  function stepShootout(s, inp, dt) {
    const a = s.players[4], k = s.players[5], b = s.ball, so = s.so, D = DIFF[s.diff];
    if (s.phase === 'aim') {
      const span = GOAL_H / 2 + 35;
      so.aim = clamp(so.aim + inp.y * 170 * dt, H / 2 - span, H / 2 + span);
      const d = Math.hypot(W - b.x, so.aim - b.y);
      a.fx = (W - b.x) / d; a.fy = (so.aim - b.y) / d;
      if (inp.p & B.SHOOT) s.charge[0] = 0;
      if (s.charge[0] >= 0) {
        s.charge[0] = Math.min(1, s.charge[0] + dt / 0.95);
        if ((inp.r & B.SHOOT) || !(inp.h & B.SHOOT)) {
          const c = Math.max(0.15, s.charge[0]);
          const ang = Math.atan2(so.aim - b.y, W - b.x) + (Math.random() - 0.5) * (0.03 + Math.max(0, c - 0.72) * 0.9);
          const v = 580 + 520 * c;
          b.vx = Math.cos(ang) * v; b.vy = Math.sin(ang) * v;
          const trueY = b.y + Math.tan(ang) * (k.x - b.x);
          so.target = Math.random() < D.guess ? trueY : H / 2 + (Math.random() * 2 - 1) * GOAL_H * 0.45;
          s.charge[0] = -1; s.phase = 'fly'; s.t = 0;
          emit(s, 'shot');
        }
      }
    } else if (s.phase === 'fly') {
      s.t += dt;
      if (s.t > D.gkReact * 0.3) {
        const dy = clamp(so.target, GT + 8, GB - 8) - k.y;
        k.y += clamp(dy, -D.dive * dt, D.dive * dt);
      }
      roll(b, dt, 0.5);
      if (dist(b, k) < PR + BR + 4) {
        b.vx = -Math.abs(b.vx) * 0.3; b.vy = (b.y - k.y) * 8;
        endShot(s, 'save');
        return;
      }
      walls(s);
      if (b.x > W + BR) endShot(s, 'goal');
      else if (b.vx <= 0 || s.t > 2.5 || Math.hypot(b.vx, b.vy) < 60) endShot(s, 'miss');
    } else if (s.phase === 'result') {
      s.t -= dt;
      roll(b, dt, 3); walls(s);
      if (s.t <= 0) {
        if (so.n >= so.max) { s.phase = 'end'; emit(s, 'end'); }
        else setupShot(s);
      }
    }
  }

  /* ── État compact envoyé sur le réseau ── */
  const r1 = v => Math.round(v * 10) / 10;
  const r2 = v => Math.round(v * 100) / 100;
  function pack(s) {
    const b = s.ball;
    return {
      ph: s.phase, pt: r2(s.t), tm: r1(s.time), sc: s.score, a: s.active, c: s.charge.map(r2),
      p: s.players.map(p => [r1(p.x), r1(p.y), r1(p.vx), r1(p.vy), r2(p.fx), r2(p.fy), r2(p.stamina),
        (p.tackleT > 0 ? 1 : 0) | (p.stunT > 0 ? 2 : 0) | (p.recoverT > 0 ? 4 : 0)]),
      b: [r1(b.x), r1(b.y), r1(b.vx), r1(b.vy), b.owner]
    };
  }

  return { W, H, PR, BR, GOAL_H, GOAL_D, GT, GB, CIRCLE, B, create, step, move, pack, clamp };
})();
/* ═══════════ FIN DE LA SIMULATION PARTAGÉE ═══════════ */

/* ═══════════ RELAIS / SERVEUR AUTORITAIRE ═══════════ */
const PORT = Number(process.env.PORT) || 8080;
// Optionnel : liste d'origines autorisées, ex. "https://moi.github.io,https://monsite.fr"
const ORIGINS = (process.env.ALLOWED_ORIGINS || '').split(',').map(o => o.trim().replace(/\/+$/, '')).filter(Boolean);
const GRACE = Number(process.env.GRACE_SECONDS) || 20;   // délai de reconnexion avant forfait
const PAUSE_SECONDS = 20, MAX_PAUSES = 3, MAX_ROOMS = 500;
const ALPHABET = 'ABCDEFGHJKMNPQRSTUVWXYZ23456789';
const STEP = 1 / 60;
const rooms = new Map();

const PAGE = path.join(__dirname, 'index.html');
const server = http.createServer((req, res) => {
  const url = req.url.split('?')[0];
  if (url === '/health') {
    res.writeHead(200, { 'Content-Type': 'text/plain', 'Access-Control-Allow-Origin': '*', 'Cache-Control': 'no-store' });
    return res.end('ok');
  }
  if ((url === '/' || url === '/index.html') && fs.existsSync(PAGE)) {
    res.writeHead(200, { 'Content-Type': 'text/html; charset=utf-8', 'Cache-Control': 'no-cache' });
    return fs.createReadStream(PAGE).pipe(res);
  }
  res.writeHead(404, { 'Content-Type': 'text/plain' });
  res.end('Not found');
});

function originAllowed({ origin, req }) {
  if (!ORIGINS.length || ORIGINS.includes(origin)) return true;
  try { return new URL(origin).host === req.headers.host; } catch { return false; }
}
const wss = new WebSocketServer({ server, maxPayload: 512, perMessageDeflate: false, verifyClient: originAllowed });

const send = (ws, msg) => { if (ws && ws.readyState === 1) ws.send(JSON.stringify(msg)); };
const broadcast = (room, msg) => room.seats.forEach(seat => seat && send(seat.ws, msg));
const newInput = () => ({ x: 0, y: 0, h: 0, p: 0, r: 0 });

function newCode() {
  let code;
  do code = Array.from({ length: 6 }, () => ALPHABET[crypto.randomInt(ALPHABET.length)]).join('');
  while (rooms.has(code));
  return code;
}

function sit(room, slot, ws) {
  const seat = { ws, token: crypto.randomBytes(16).toString('hex'), pauses: MAX_PAUSES };
  room.seats[slot] = seat;
  ws.room = room; ws.slot = slot;
  send(ws, { t: 'joined', code: room.code, slot, token: seat.token });
}

function snapshot(room) {
  const msg = { t: 's', k: room.tick, ...Sim.pack(room.game), ev: room.events };
  room.events = [];
  return msg;
}

function startGame(room) {
  room.matches++;
  room.game = Sim.create({ mode: 'match', duration: room.duration, humans: [true, true], kickTeam: (room.matches - 1) % 2 });
  room.game.t = 3; // compte à rebours du premier engagement
  room.inputs = [newInput(), newInput()];
  room.events = []; room.paused = null; room.result = null; room.rematch = [false, false];
  room.seats.forEach(seat => { seat.pauses = MAX_PAUSES; });
  broadcast(room, { t: 'start', match: room.matches });
  broadcast(room, snapshot(room));
}

function tryStart(room) {
  if (!room.game && room.seats.every(seat => seat && seat.ws)) startGame(room);
}

function finish(room, winner, reason) {
  room.game.phase = 'end';
  room.paused = null;
  room.result = { t: 'end', winner, reason, score: room.game.score, match: room.matches };
  room.endedAt = Date.now();
  broadcast(room, snapshot(room));
  broadcast(room, room.result);
}

function destroy(room) {
  room.seats.forEach(seat => { if (seat && seat.ws) seat.ws.room = null; });
  rooms.delete(room.code);
}

/** Départ volontaire : forfait immédiat si un match est en cours. */
function leave(ws) {
  const room = ws.room;
  if (!room) return;
  const other = room.seats[1 - ws.slot];
  if (room.game && room.game.phase !== 'end' && other) finish(room, 1 - ws.slot, 'forfeit');
  if (other) send(other.ws, { t: 'left' });
  destroy(room);
  ws.room = null;
}

/** Coupure involontaire : la place est conservée pendant le délai de grâce. */
function disconnect(ws) {
  const room = ws.room;
  if (!room) return;
  const seat = room.seats[ws.slot];
  if (!seat || seat.ws !== ws) return;
  seat.ws = null;
  room.inputs[ws.slot] = newInput();
  room.rematch = [false, false];
  const other = room.seats[1 - ws.slot];
  if (room.game && room.game.phase !== 'end') {
    if (!room.paused || room.paused.why !== 'lost')
      room.paused = { why: 'lost', slot: ws.slot, until: Date.now() + GRACE * 1000 };
    if (other) send(other.ws, { t: 'opp', up: false, grace: GRACE });
  } else if (other) send(other.ws, { t: 'opp', up: false, grace: 0 });
}

function rejoin(ws, room, slot) {
  const seat = room.seats[slot];
  if (seat.ws && seat.ws !== ws) { seat.ws.room = null; seat.ws.terminate(); }
  seat.ws = ws; ws.room = room; ws.slot = slot;
  room.emptySince = 0;
  send(ws, { t: 'joined', code: room.code, slot, token: seat.token, rejoin: true });
  const other = room.seats[1 - slot];
  if (other) send(other.ws, { t: 'opp', up: true });
  if (!room.game) return tryStart(room);
  send(ws, { t: 'start', match: room.matches, resume: true });
  if (room.game.phase === 'end') {
    send(ws, snapshot(room));
    if (room.result) send(ws, room.result);
    return;
  }
  if (room.paused && room.paused.why === 'lost') {
    if (other && other.ws) { room.paused = null; broadcast(room, { t: 'resumed' }); }
    else {
      room.paused = { why: 'lost', slot: 1 - slot, until: Date.now() + GRACE * 1000 };
      send(ws, { t: 'opp', up: false, grace: GRACE });
    }
  } else if (room.paused) {
    send(ws, { t: 'paused', by: room.paused.slot, secs: Math.ceil((room.paused.until - Date.now()) / 1000) });
  }
  send(ws, snapshot(room));
}

const axis = v => (Number.isFinite(v) ? Math.max(-1, Math.min(1, v)) : 0);

function handle(ws, m) {
  const room = ws.room;
  switch (m.t) {
    case 'ping':
      send(ws, { t: 'pong', c: Number(m.c) || 0 });
      break;
    case 'create': {
      leave(ws);
      if (rooms.size >= MAX_ROOMS) return send(ws, { t: 'error', code: 'BUSY' });
      const r = {
        code: newCode(), seats: [null, null], game: null, inputs: [newInput(), newInput()], events: [],
        duration: [60, 120, 180].includes(m.duration) ? m.duration : 120,
        tick: 0, matches: 0, paused: null, result: null, rematch: [false, false],
        createdAt: Date.now(), emptySince: 0, endedAt: 0
      };
      rooms.set(r.code, r);
      sit(r, 0, ws);
      break;
    }
    case 'join': {
      const r = rooms.get(String(m.code || '').toUpperCase().slice(0, 6));
      const slot = r ? r.seats.indexOf(null) : -1;
      if (!r || slot < 0) {
        if (++ws.fails > 10) return ws.close(1008, 'too many attempts');
        return send(ws, { t: 'error', code: r ? 'FULL' : 'NOROOM' });
      }
      leave(ws);
      sit(r, slot, ws);
      tryStart(r);
      break;
    }
    case 'rejoin': {
      const r = rooms.get(String(m.code || ''));
      const slot = r ? r.seats.findIndex(s => s && s.token === m.token) : -1;
      if (slot < 0) return send(ws, { t: 'error', code: 'NOROOM' });
      rejoin(ws, r, slot);
      break;
    }
    case 'in': {
      if (!room || !room.game || room.paused) return;
      const inp = room.inputs[ws.slot];
      let x = axis(m.x), y = axis(m.y);
      const len = Math.hypot(x, y);
      if (len > 1) { x /= len; y /= len; }   // anti-triche : vitesse bornée
      inp.x = x; inp.y = y;
      inp.h = m.h & 31; inp.p |= m.p & 31; inp.r |= m.r & 31;
      break;
    }
    case 'pause': {
      if (!room || !room.game || room.paused || room.game.phase === 'end') return;
      const seat = room.seats[ws.slot];
      if (seat.pauses <= 0) return send(ws, { t: 'nopause' });
      seat.pauses--;
      room.paused = { why: 'pause', slot: ws.slot, until: Date.now() + PAUSE_SECONDS * 1000 };
      room.inputs = [newInput(), newInput()];
      broadcast(room, { t: 'paused', by: ws.slot, secs: PAUSE_SECONDS });
      break;
    }
    case 'resume':
      if (room && room.paused && room.paused.why === 'pause' && room.paused.slot === ws.slot) {
        room.paused = null;
        broadcast(room, { t: 'resumed' });
      }
      break;
    case 'rematch': {
      if (!room || !room.game || room.game.phase !== 'end') return;
      room.rematch[ws.slot] = true;
      const other = room.seats[1 - ws.slot];
      if (room.rematch[0] && room.rematch[1] && room.seats.every(s => s && s.ws)) startGame(room);
      else if (other) send(other.ws, { t: 'rematch' });
      break;
    }
    case 'leave':
      leave(ws);
      break;
  }
}

wss.on('connection', ws => {
  ws.isAlive = true; ws.budget = 400; ws.stamp = Date.now(); ws.fails = 0; ws.room = null;
  ws.on('pong', () => { ws.isAlive = true; });
  ws.on('message', data => {
    const now = Date.now();
    ws.budget = Math.min(400, ws.budget + (now - ws.stamp) * 0.15); // 150 messages/s max
    ws.stamp = now;
    if (--ws.budget < 0) return ws.close(1008, 'rate limit');
    let m;
    try { m = JSON.parse(data); } catch { return; }
    if (m && typeof m.t === 'string') handle(ws, m);
  });
  ws.on('close', () => disconnect(ws));
  ws.on('error', () => {});
});

function tickRoom(room) {
  const g = room.game;
  if (!g) return;
  room.tick++;
  if (room.paused) {
    if (Date.now() < room.paused.until) return;
    if (room.paused.why === 'lost') return finish(room, 1 - room.paused.slot, 'forfeit');
    room.paused = null;
    broadcast(room, { t: 'resumed' });
  }
  if (g.phase === 'end') return;
  room.events.push(...Sim.step(g, room.inputs, STEP));
  room.inputs.forEach(i => { i.p = 0; i.r = 0; });
  if (g.phase === 'end') {
    const [a, b] = g.score;
    return finish(room, a === b ? -1 : a > b ? 0 : 1, 'time');
  }
  if (room.tick % 2 === 0) broadcast(room, snapshot(room)); // 30 états/s
}

let last = performance.now(), acc = 0;
setInterval(() => {
  const now = performance.now();
  acc += Math.min(250, now - last) / 1000;
  last = now;
  while (acc >= STEP) { acc -= STEP; rooms.forEach(tickRoom); }
}, 1000 / 60);

// Connexions mortes
setInterval(() => {
  wss.clients.forEach(ws => {
    if (!ws.isAlive) return ws.terminate();
    ws.isAlive = false;
    ws.ping();
  });
}, 5000);

// Nettoyage des salles abandonnées
setInterval(() => {
  const now = Date.now();
  rooms.forEach(room => {
    if (room.seats.some(s => s && s.ws)) room.emptySince = 0;
    else room.emptySince = room.emptySince || now;
    const empty = room.emptySince && now - room.emptySince > (room.game ? (GRACE + 10) * 1000 : 120000);
    const stale = (!room.game && now - room.createdAt > 30 * 60000) ||
      (room.game && room.game.phase === 'end' && now - room.endedAt > 10 * 60000);
    if (empty || stale) {
      broadcast(room, { t: 'left' });
      destroy(room);
    }
  });
}, 5000);

server.listen(PORT, () => console.log(`Foot Arcade : http://localhost:${PORT} (WebSocket sur le même port)`));
