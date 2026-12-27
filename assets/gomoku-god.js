/* HSX ARCADE · 毒舌五子棋 · 棋神引擎（Web Worker）
 * - 3^8 预计算棋型表 + 增量点位评分（落子只重算受影响的 4 条线）
 * - VCF 连续冲四算杀 / VCT 连续活三算杀（防守方应手全集，结论可靠）
 * - 迭代加深 PVS Alpha-Beta + Zobrist 置换表 + 冲四强制延伸
 * - 落子前反查对手 VCF，防被偷鸡
 * 同一文件既可作为 Worker 加载，也可在 Node 中 require 做对殴测试。
 */
(function () {
  'use strict';

  const N = 15, NN = N * N;
  const BLACK = 1, WHITE = 2;
  const S_NONE = 0, S_SLEEP2 = 1, S_OPEN2 = 2, S_SLEEP3 = 3, S_OPEN3 = 4, S_FOUR = 5, S_OPEN4 = 6, S_FIVE = 7, S_OVER = 8;
  const SC_FIVE = 10000000, SC_OPEN4 = 1000000, SC_43 = 200000, SC_33 = 50000;
  const SC_F = 2200, SC_O3 = 2600, SC_S3 = 400, SC_O2 = 320, SC_S2 = 60;
  const CAP = 60000;
  const WIN = 100000000;
  const now = () => (typeof performance !== 'undefined' ? performance.now() : Date.now());

  /* ---------- 1. 3^8 棋型表：中心为己子，左右各 4 格（0 空 / 1 己 / 2 堵） ---------- */
  const POW3 = [1, 3, 9, 27, 81, 243, 729, 2187];
  const WIDX = [0, 1, 2, 3, 5, 6, 7, 8];
  const KEYS = 6561;
  const _w = new Int8Array(9);
  function decodeKey(key) {
    _w[4] = 1;
    for (let i = 0; i < 8; i++) { const v = key % 3; _w[WIDX[i]] = v; key = (key - v) / 3; }
  }
  function runThrough() {
    let L = 4, R = 4;
    while (L > 0 && _w[L - 1] === 1) L--;
    while (R < 8 && _w[R + 1] === 1) R++;
    return R - L + 1;
  }
  const FOURLV = new Int8Array(KEYS).fill(-1);
  function fourLevel(key) {
    let v = FOURLV[key];
    if (v >= 0) return v;
    decodeKey(key);
    const run = runThrough();
    if (run >= 6) v = S_OVER;
    else if (run === 5) v = S_FIVE;
    else {
      let fp = 0;
      for (let i = 0; i < 9; i++) {
        if (_w[i] !== 0) continue;
        _w[i] = 1;
        if (runThrough() >= 5) fp++;
        _w[i] = 0;
      }
      v = fp >= 2 ? S_OPEN4 : (fp === 1 ? S_FOUR : S_NONE);
    }
    FOURLV[key] = v;
    return v;
  }
  const digitAt = (key, d) => Math.floor(key / POW3[d]) % 3;
  const THREELV = new Int8Array(KEYS).fill(-1);
  function threeLevel(key) {
    let v = THREELV[key];
    if (v >= 0) return v;
    v = fourLevel(key);
    if (v === S_NONE) {
      for (let d = 0; d < 8; d++) {
        if (digitAt(key, d) !== 0) continue;
        const f = fourLevel(key + POW3[d]);
        if (f === S_OPEN4) { v = S_OPEN3; break; }
        if (f === S_FOUR) v = S_SLEEP3;
      }
    }
    THREELV[key] = v;
    return v;
  }
  const PAT = new Uint8Array(KEYS);
  for (let key = 0; key < KEYS; key++) {
    let v = threeLevel(key);
    if (v === S_NONE) {
      for (let d = 0; d < 8; d++) {
        if (digitAt(key, d) !== 0) continue;
        const t = threeLevel(key + POW3[d]);
        if (t === S_OPEN3) { v = S_OPEN2; break; }
        if (t === S_SLEEP3) v = S_SLEEP2;
      }
    }
    PAT[key] = v;
  }

  /* ---------- 2. 棋盘几何与 Zobrist ---------- */
  const DR = [0, 1, 1, 1], DC = [1, 0, 1, -1];
  const NBR = new Int16Array(NN * 36);
  for (let p = 0; p < NN; p++) {
    const r = (p / N) | 0, c = p % N;
    for (let d = 0; d < 4; d++) {
      for (let k = -4; k <= 4; k++) {
        const rr = r + DR[d] * k, cc = c + DC[d] * k;
        NBR[(p * 4 + d) * 9 + k + 4] = (rr >= 0 && rr < N && cc >= 0 && cc < N) ? rr * N + cc : -1;
      }
    }
  }
  let seed = 0x2545f491;
  function rnd() { seed ^= seed << 13; seed ^= seed >>> 17; seed ^= seed << 5; return seed | 0; }
  const Z1 = new Int32Array(NN * 2), Z2 = new Int32Array(NN * 2);
  for (let i = 0; i < NN * 2; i++) { Z1[i] = rnd(); Z2[i] = rnd(); }

  /* ---------- 3. 增量状态 ---------- */
  const board = new Int8Array(NN);
  const nb = new Int16Array(NN);
  const shp = [null, new Uint8Array(NN * 4), new Uint8Array(NN * 4)];
  const ps = [null, new Int32Array(NN), new Int32Array(NN)];
  const forb = new Uint8Array(NN);
  const tot = [0, 0, 0];
  let forbOn = false;
  let h1 = 0, h2 = 0;

  function reset() {
    board.fill(0); nb.fill(0);
    shp[1].fill(0); shp[2].fill(0);
    ps[1].fill(0); ps[2].fill(0);
    forb.fill(0);
    tot[1] = 0; tot[2] = 0;
    h1 = 0; h2 = 0;
  }

  function combine(o, sh, forbid) {
    let five = 0, over = 0, open4 = 0, four = 0, open3 = 0, sleep3 = 0, open2 = 0, sleep2 = 0;
    for (let i = 0; i < 4; i++) {
      switch (sh[o + i]) {
        case S_FIVE: five++; break;
        case S_OVER: over++; break;
        case S_OPEN4: open4++; break;
        case S_FOUR: four++; break;
        case S_OPEN3: open3++; break;
        case S_SLEEP3: sleep3++; break;
        case S_OPEN2: open2++; break;
        case S_SLEEP2: sleep2++; break;
        default: break;
      }
    }
    if (five) return SC_FIVE;
    if (over) return forbid ? -1 : SC_FIVE;
    if (forbid && (open4 + four >= 2 || open3 >= 2)) return -1;
    if (open4 || four >= 2) return SC_OPEN4;
    if (four && open3) return SC_43;
    if (open3 >= 2) return SC_33;
    return four * SC_F + open3 * SC_O3 + sleep3 * SC_S3 + open2 * SC_O2 + sleep2 * SC_S2;
  }

  function keyAt(p, d, c) {
    const base = (p * 4 + d) * 9;
    let key = 0;
    for (let i = 0; i < 8; i++) {
      const q = NBR[base + WIDX[i]];
      let v;
      if (q < 0) v = 2;
      else { const b = board[q]; v = b === 0 ? 0 : (b === c ? 1 : 2); }
      key += v * POW3[i];
    }
    return key;
  }
  function refreshDir(p, d) {
    const o = p * 4 + d;
    shp[1][o] = PAT[keyAt(p, d, 1)];
    shp[2][o] = PAT[keyAt(p, d, 2)];
  }
  function rescore(p) {
    const o = p * 4;
    for (let c = 1; c <= 2; c++) {
      let v = combine(o, shp[c], c === BLACK && forbOn);
      if (c === BLACK) forb[p] = v < 0 ? 1 : 0;
      if (v < 0) v = 0;
      const arr = ps[c], old = arr[p];
      if (old !== v) {
        tot[c] += (v < CAP ? v : CAP) - (old < CAP ? old : CAP);
        arr[p] = v;
      }
    }
  }
  function touchLines(p) {
    for (let d = 0; d < 4; d++) {
      const base = (p * 4 + d) * 9;
      for (let k = 0; k < 9; k++) {
        if (k === 4) continue;
        const q = NBR[base + k];
        if (q >= 0 && board[q] === 0) { refreshDir(q, d); rescore(q); }
      }
    }
  }
  function nbAdd(p, delta) {
    const r = (p / N) | 0, c = p % N;
    for (let dr = -2; dr <= 2; dr++) {
      const rr = r + dr;
      if (rr < 0 || rr >= N) continue;
      for (let dc = -2; dc <= 2; dc++) {
        const cc = c + dc;
        if (cc < 0 || cc >= N) continue;
        nb[rr * N + cc] += delta;
      }
    }
  }
  function make(p, c) {
    board[p] = c;
    h1 ^= Z1[p * 2 + c - 1]; h2 ^= Z2[p * 2 + c - 1];
    for (let cc = 1; cc <= 2; cc++) {
      const old = ps[cc][p];
      if (old) { tot[cc] -= (old < CAP ? old : CAP); ps[cc][p] = 0; }
    }
    forb[p] = 0;
    nbAdd(p, 1);
    touchLines(p);
  }
  function unmake(p) {
    const c = board[p];
    board[p] = 0;
    h1 ^= Z1[p * 2 + c - 1]; h2 ^= Z2[p * 2 + c - 1];
    nbAdd(p, -1);
    for (let d = 0; d < 4; d++) refreshDir(p, d);
    rescore(p);
    touchLines(p);
  }
  function hasFour(c, p) {
    const s = shp[c], o = p * 4;
    for (let i = 0; i < 4; i++) {
      const v = s[o + i];
      if (v === S_FOUR || v === S_OPEN4 || v === S_FIVE || v === S_OVER) return true;
    }
    return false;
  }
  function hasOpen3(c, p) {
    const s = shp[c], o = p * 4;
    for (let i = 0; i < 4; i++) if (s[o + i] === S_OPEN3) return true;
    return false;
  }

  /* ---------- 4. 走法生成（带威胁剪枝） ---------- */
  const MAXPLY = 64;
  const mvBuf = [], scBuf = [];
  for (let i = 0; i < MAXPLY; i++) { mvBuf.push(new Int16Array(NN)); scBuf.push(new Float64Array(NN)); }
  let genFlag = 0, genMaxA = 0, genMaxD = 0; // genFlag: 1 我方成五 / 2 必败 / 3 我方活四

  function gen(me, ply, width) {
    const opp = 3 - me, A = ps[me], D = ps[opp];
    const mv = mvBuf[ply], sc = scBuf[ply];
    const meForb = me === BLACK && forbOn;
    let cnt = 0, oppFive = -1, oppFiveCnt = 0, myOpen4 = -1, oppThreat = false;
    genMaxA = 0; genMaxD = 0; genFlag = 0;
    for (let p = 0; p < NN; p++) {
      if (board[p] !== 0 || nb[p] === 0) continue;
      const a = A[p], d = D[p];
      if (a >= SC_FIVE) { genFlag = 1; mv[0] = p; return 1; }
      if (d >= SC_FIVE) { oppFiveCnt++; oppFive = p; }
      else if (d >= SC_OPEN4) oppThreat = true;
      if (d > genMaxD) genMaxD = d;
      if (meForb && forb[p]) continue;
      if (a > genMaxA) genMaxA = a;
      if (a >= SC_OPEN4) myOpen4 = p;
      mv[cnt] = p; sc[cnt] = a + d * 0.85; cnt++;
    }
    if (oppFiveCnt > 0) {
      if (oppFiveCnt >= 2 || (meForb && forb[oppFive])) { genFlag = 2; return 0; }
      mv[0] = oppFive; return 1;
    }
    if (myOpen4 >= 0) { genFlag = 3; mv[0] = myOpen4; return 1; }
    if (oppThreat) {
      let k = 0;
      for (let i = 0; i < cnt; i++) {
        const p = mv[i];
        if (hasFour(me, p) || hasFour(opp, p)) { mv[k] = p; sc[k] = sc[i]; k++; }
      }
      cnt = k;
      if (width < 14) width = 14;
    }
    const lim = cnt < width ? cnt : width;
    for (let i = 0; i < lim; i++) {
      let bi = i;
      for (let j = i + 1; j < cnt; j++) if (sc[j] > sc[bi]) bi = j;
      if (bi !== i) {
        const tp = mv[i]; mv[i] = mv[bi]; mv[bi] = tp;
        const ts = sc[i]; sc[i] = sc[bi]; sc[bi] = ts;
      }
    }
    return lim;
  }

  function leafEval(me) {
    const opp = 3 - me;
    let v = tot[me] - tot[opp] * 0.92;
    if (genMaxA >= SC_43 && genMaxD < SC_43) v += 250000;
    return v;
  }

  /* ---------- 5. 迭代加深 PVS + 置换表 ---------- */
  const TT_SIZE = 1 << 20, TT_MASK = TT_SIZE - 1;
  const ttK = new Int32Array(TT_SIZE), ttV = new Int32Array(TT_SIZE);
  const ttD = new Int8Array(TT_SIZE), ttF = new Int8Array(TT_SIZE), ttM = new Int16Array(TT_SIZE);
  let nodes = 0, deadline = 0, timedOut = false, maxPly = 20, lastDepth = 0;

  function negamax(depth, alpha, beta, me, ply) {
    if (((++nodes) & 1023) === 0 && now() > deadline) timedOut = true;
    if (timedOut) return 0;
    const opp = 3 - me;
    const idx = h1 & TT_MASK;
    let ttMove = -1;
    if (ttF[idx] !== 0 && ttK[idx] === h2) {
      ttMove = ttM[idx];
      if (ttD[idx] >= depth) {
        let v = ttV[idx];
        if (v > WIN / 2) v -= ply; else if (v < -WIN / 2) v += ply;
        const f = ttF[idx];
        if (f === 1) return v;
        if (f === 2 && v > alpha) alpha = v;
        else if (f === 3 && v < beta) beta = v;
        if (alpha >= beta) return v;
      }
    }
    const cnt = gen(me, ply, ply <= 2 ? 12 : 9);
    if (genFlag === 1) return WIN - ply;
    if (genFlag === 2) return -(WIN - ply - 1);
    if (genFlag === 3) return WIN - ply - 2;
    if (cnt === 0) return 0;
    if (depth <= 0) {
      if (cnt === 1 && ply < maxPly) depth = 1;
      else return leafEval(me);
    }
    const mv = mvBuf[ply];
    if (ttMove >= 0) {
      for (let i = 1; i < cnt; i++) {
        if (mv[i] === ttMove) { const t = mv[0]; mv[0] = mv[i]; mv[i] = t; break; }
      }
    }
    let best = -WIN * 2, bestMove = mv[0];
    const a0 = alpha;
    for (let i = 0; i < cnt; i++) {
      const p = mv[i];
      make(p, me);
      const nd = (cnt === 1 && ply < maxPly) ? depth : depth - 1;
      let v;
      if (i === 0) v = -negamax(nd, -beta, -alpha, opp, ply + 1);
      else {
        v = -negamax(nd, -alpha - 1, -alpha, opp, ply + 1);
        if (!timedOut && v > alpha && v < beta) v = -negamax(nd, -beta, -alpha, opp, ply + 1);
      }
      unmake(p);
      if (timedOut) return 0;
      if (v > best) { best = v; bestMove = p; }
      if (v > alpha) alpha = v;
      if (alpha >= beta) break;
    }
    let sv = best;
    if (sv > WIN / 2) sv += ply; else if (sv < -WIN / 2) sv -= ply;
    ttK[idx] = h2; ttV[idx] = sv; ttD[idx] = depth; ttM[idx] = bestMove;
    ttF[idx] = best <= a0 ? 3 : (best >= beta ? 2 : 1);
    return best;
  }

  function searchRoot(me, stopAt) {
    const opp = 3 - me;
    const cnt = gen(me, 0, 18);
    const first = mvBuf[0][0];
    if (genFlag === 1 || genFlag === 3) return { move: first, score: WIN, list: [first] };
    if (cnt === 0) return { move: -1, score: -WIN, list: [] };
    const order = Array.from(mvBuf[0].subarray(0, cnt));
    if (cnt === 1) return { move: order[0], score: 0, list: order };
    deadline = stopAt; timedOut = false;
    let best = order[0], bestScore = -WIN * 3;
    lastDepth = 0;
    for (let depth = 2; depth <= 16; depth++) {
      maxPly = depth + 8;
      let alpha = -WIN * 2;
      const beta = WIN * 2;
      const scores = new Array(order.length).fill(-WIN * 3);
      let iterBest = -1, iterScore = -WIN * 3;
      for (let i = 0; i < order.length; i++) {
        const p = order[i];
        make(p, me);
        let v;
        if (i === 0) v = -negamax(depth - 1, -beta, -alpha, opp, 1);
        else {
          v = -negamax(depth - 1, -alpha - 1, -alpha, opp, 1);
          if (!timedOut && v > alpha) v = -negamax(depth - 1, -beta, -alpha, opp, 1);
        }
        unmake(p);
        if (timedOut) break;
        scores[i] = v;
        if (v > iterScore) { iterScore = v; iterBest = p; }
        if (v > alpha) alpha = v;
      }
      if (timedOut) {
        if (iterBest >= 0) { best = iterBest; bestScore = iterScore; }
        break;
      }
      const idxs = order.map((_, i) => i).sort((a, b) => scores[b] - scores[a]);
      const reordered = idxs.map(i => order[i]);
      for (let i = 0; i < order.length; i++) order[i] = reordered[i];
      best = order[0]; bestScore = scores[idxs[0]]; lastDepth = depth;
      if (bestScore >= WIN / 2) break;
      if (now() > stopAt - 5) break;
    }
    const list = order.slice();
    const bi = list.indexOf(best);
    if (bi > 0) { list.splice(bi, 1); list.unshift(best); }
    return { move: best, score: bestScore, list };
  }

  /* ---------- 6. VCF / VCT 威胁空间算杀 ---------- */
  let vDeadline = 0, vNodes = 0, vTimeout = false;
  const vMemo = new Map();
  const memoKey = (flag) => (h1 >>> 0) * 2048 + ((h2 >>> 0) & 511) * 4 + flag;

  function vAtt(att, d, onlyFours) {
    if (((++vNodes) & 255) === 0 && now() > vDeadline) vTimeout = true;
    if (vTimeout) return -1;
    const def = 3 - att, A = ps[att], D = ps[def];
    const attForb = att === BLACK && forbOn;
    let defFive = -1, defFiveCnt = 0, attOpen4 = -1, defThreat = false;
    for (let p = 0; p < NN; p++) {
      if (board[p] !== 0 || nb[p] === 0) continue;
      if (A[p] >= SC_FIVE) return p;
      const dd = D[p];
      if (dd >= SC_FIVE) { defFiveCnt++; defFive = p; }
      else if (dd >= SC_OPEN4) defThreat = true;
      if (A[p] >= SC_OPEN4 && !(attForb && forb[p])) attOpen4 = p;
    }
    if (defFiveCnt >= 2) return -1;
    if (defFiveCnt === 1) {
      const p = defFive;
      if (d <= 0 || (attForb && forb[p])) return -1;
      if (!(hasFour(att, p) || (!onlyFours && hasOpen3(att, p)))) return -1;
      make(p, att);
      const ok = vDef(att, d - 1, onlyFours);
      unmake(p);
      return ok ? p : -1;
    }
    if (attOpen4 >= 0) return attOpen4;
    if (d <= 0) return -1;
    const mk = memoKey(onlyFours ? 1 : 2);
    const seen = vMemo.get(mk);
    if (seen !== undefined && seen >= d) return -1;
    const allowThree = !onlyFours && !defThreat;
    const list = [];
    for (let p = 0; p < NN; p++) {
      if (board[p] !== 0 || nb[p] === 0) continue;
      if (attForb && forb[p]) continue;
      if (hasFour(att, p) || (allowThree && (hasOpen3(att, p) || A[p] >= SC_33))) list.push(p);
    }
    list.sort((a, b) => A[b] - A[a]);
    const lim = Math.min(list.length, onlyFours ? 24 : 12);
    for (let i = 0; i < lim; i++) {
      const p = list[i];
      make(p, att);
      const ok = vDef(att, d - 1, onlyFours);
      unmake(p);
      if (vTimeout) return -1;
      if (ok) return p;
    }
    vMemo.set(mk, d);
    return -1;
  }

  function vDef(att, d, onlyFours) {
    if (vTimeout) return false;
    const def = 3 - att, A = ps[att], D = ps[def];
    const defForb = def === BLACK && forbOn;
    let attFiveCnt = 0, attFive = -1, hasThreat = false;
    for (let p = 0; p < NN; p++) {
      if (board[p] !== 0 || nb[p] === 0) continue;
      if (D[p] >= SC_FIVE) return false;
      const a = A[p];
      if (a >= SC_FIVE) { attFiveCnt++; attFive = p; }
      else if (a >= SC_OPEN4) hasThreat = true;
    }
    if (attFiveCnt >= 2) return true;
    if (attFiveCnt === 1) {
      if (defForb && forb[attFive]) return true;
      make(attFive, def);
      const r = vAtt(att, d, onlyFours) >= 0;
      unmake(attFive);
      return r;
    }
    if (onlyFours || !hasThreat) return false;
    const replies = [];
    for (let p = 0; p < NN; p++) {
      if (board[p] !== 0 || nb[p] === 0) continue;
      if (defForb && forb[p]) continue;
      if (hasFour(att, p) || hasFour(def, p)) replies.push(p);
    }
    for (let i = 0; i < replies.length; i++) {
      const p = replies[i];
      make(p, def);
      const ok = vAtt(att, d, onlyFours) >= 0;
      unmake(p);
      if (vTimeout || !ok) return false;
    }
    return true;
  }

  function runV(att, onlyFours, ms, depth) {
    vDeadline = now() + ms; vTimeout = false; vNodes = 0; vMemo.clear();
    const r = vAtt(att, depth, onlyFours);
    return r;
  }

  /* ---------- 7. 总控 ---------- */
  function think(req) {
    const t0 = now();
    const timeMs = Math.max(200, Math.min(6000, Number(req.timeMs) || 1800));
    forbOn = !!req.forbidden;
    reset();
    nodes = 0; lastDepth = 0;
    const moves = Array.isArray(req.moves) ? req.moves : [];
    for (const m of moves) {
      const p = m.r * N + m.c;
      if (p >= 0 && p < NN && board[p] === 0) make(p, m.color === WHITE ? WHITE : BLACK);
    }
    const me = req.aiColor === WHITE ? WHITE : BLACK, opp = 3 - me;
    const done = (p, tag, extra) => Object.assign({
      r: (p / N) | 0, c: p % N, tag, depth: lastDepth, nodes, ms: Math.round(now() - t0)
    }, extra || {});

    if (moves.length === 0) return done(7 * N + 7, 'book');
    if (moves.length === 1) {
      const m = moves[0];
      let best = -1, bd = 1e9;
      for (const [dr, dc] of [[-1, 1], [-1, -1], [1, 1], [1, -1]]) {
        const r = m.r + dr, c = m.c + dc;
        if (r < 0 || r >= N || c < 0 || c >= N) continue;
        const dist = Math.abs(r - 7) + Math.abs(c - 7);
        if (dist < bd) { bd = dist; best = r * N + c; }
      }
      if (best >= 0 && board[best] === 0) return done(best, 'book');
    }

    const cnt = gen(me, 0, 30);
    if (genFlag === 1 || genFlag === 3) return done(mvBuf[0][0], 'win');
    if (genFlag === 2) {
      for (let p = 0; p < NN; p++) if (board[p] === 0 && ps[opp][p] >= SC_FIVE) return done(p, 'lost');
    }
    if (cnt === 0) {
      for (let p = 0; p < NN; p++) if (board[p] === 0) return done(p, 'any');
    }
    if (cnt === 1) return done(mvBuf[0][0], 'forced');

    let v = runV(me, true, Math.min(320, timeMs * 0.18), 24);
    if (v >= 0) return done(v, 'vcf');
    v = runV(me, false, Math.min(520, timeMs * 0.28), 9);
    if (v >= 0) return done(v, 'vct');

    const reserve = Math.min(360, timeMs * 0.2);
    const sr = searchRoot(me, t0 + timeMs - reserve);
    let pick = sr.move;
    if (sr.score < WIN / 2 && sr.list.length > 1) {
      const list = sr.list.slice(0, 8);
      for (let i = 0; i < list.length; i++) {
        const left = t0 + timeMs - now();
        if (left < 12) break;
        const p = list[i];
        make(p, me);
        const ov = runV(opp, true, Math.min(80, left), 20);
        unmake(p);
        if (ov < 0) { pick = p; break; }
      }
    }
    if (pick < 0) {
      for (let p = 0; p < NN; p++) if (board[p] === 0) { pick = p; break; }
    }
    return done(pick, sr.score >= WIN / 2 ? 'kill' : 'search', { score: sr.score });
  }

  if (typeof module !== 'undefined' && module.exports) {
    module.exports = { think };
  } else if (typeof self !== 'undefined' && typeof self.postMessage === 'function') {
    self.onmessage = function (e) {
      const d = e.data || {};
      if (d.type !== 'think') return;
      let res;
      try { res = think(d); } catch (err) { res = { error: String((err && err.message) || err) }; }
      self.postMessage(Object.assign({ type: 'move', id: d.id }, res));
    };
  }
})();
