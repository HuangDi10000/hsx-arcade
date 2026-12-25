/**
 * HSX ARCADE · 红中麻将 核心引擎与「向听数 + 有效进张」智能 AI
 * 牌码：0..8 万, 9..17 筒, 18..26 条, 27 红中（万能癞子）
 */
export const RED_DRAGON = 27;
export const CN_NUMS = ['', '一', '二', '三', '四', '五', '六', '七', '八', '九'];

export function tileSuit(code) { return code === RED_DRAGON ? 3 : Math.floor(code / 9); }
export function tileNum(code) { return code === RED_DRAGON ? 0 : (code % 9) + 1; }
export function tileName(code) {
  if (code === RED_DRAGON) return '红中';
  return CN_NUMS[tileNum(code)] + ['万', '筒', '条'][tileSuit(code)];
}
export function isMaHit(code) {
  if (code === RED_DRAGON) return true;
  const n = tileNum(code);
  return n === 1 || n === 5 || n === 9;
}
export function sortHand(arr) {
  return arr.sort((a, b) => {
    if (a === RED_DRAGON && b !== RED_DRAGON) return -1;
    if (b === RED_DRAGON && a !== RED_DRAGON) return 1;
    return a - b;
  });
}
export function countTiles(arr) {
  const c = new Int8Array(28);
  for (let i = 0; i < arr.length; i++) c[arr[i]]++;
  return c;
}

/* ==================== 1. 精确记忆化 0~4 红中癞子胡牌判定 ==================== */
const SUIT_MELDS_MEMO = new Map();
function minLaiziForSuitMelds(cnt9) {
  let key = 0;
  for (let i = 0; i < 9; i++) key = key * 5 + cnt9[i];
  if (key === 0) return 0;
  const hit = SUIT_MELDS_MEMO.get(key);
  if (hit !== undefined) return hit;

  let first = 0;
  while (first < 9 && cnt9[first] === 0) first++;
  let best = 99;

  if (cnt9[first] >= 3) {
    cnt9[first] -= 3; best = Math.min(best, minLaiziForSuitMelds(cnt9)); cnt9[first] += 3;
  } else if (cnt9[first] === 2) {
    cnt9[first] -= 2; best = Math.min(best, 1 + minLaiziForSuitMelds(cnt9)); cnt9[first] += 2;
  } else if (cnt9[first] === 1) {
    cnt9[first] -= 1; best = Math.min(best, 2 + minLaiziForSuitMelds(cnt9)); cnt9[first] += 1;
  }

  if (first <= 6) {
    const a = cnt9[first] > 0 ? 1 : 0;
    const b = cnt9[first + 1] > 0 ? 1 : 0;
    const c = cnt9[first + 2] > 0 ? 1 : 0;
    const need = 3 - (a + b + c);
    if (need < best) {
      cnt9[first] -= a; cnt9[first + 1] -= b; cnt9[first + 2] -= c;
      best = Math.min(best, need + minLaiziForSuitMelds(cnt9));
      cnt9[first] += a; cnt9[first + 1] += b; cnt9[first + 2] += c;
    }
  }
  if (first >= 1 && first <= 7 && cnt9[first + 1] > 0) {
    cnt9[first]--; cnt9[first + 1]--;
    best = Math.min(best, 1 + minLaiziForSuitMelds(cnt9));
    cnt9[first]++; cnt9[first + 1]++;
  }
  SUIT_MELDS_MEMO.set(key, best);
  return best;
}

function minLaiziForAllMelds(counts) {
  let total = 0;
  for (let s = 0; s < 3; s++) {
    const sub = new Int8Array(9);
    for (let i = 0; i < 9; i++) sub[i] = counts[s * 9 + i];
    total += minLaiziForSuitMelds(sub);
  }
  return total;
}

function canStandardHu(counts, laizi) {
  if (laizi >= 2 && minLaiziForAllMelds(counts) <= laizi - 2) return true;
  for (let i = 0; i < 27; i++) {
    if (counts[i] >= 2) {
      counts[i] -= 2; const ok = minLaiziForAllMelds(counts) <= laizi; counts[i] += 2;
      if (ok) return true;
    } else if (counts[i] === 1 && laizi >= 1) {
      counts[i] -= 1; const ok = minLaiziForAllMelds(counts) <= laizi - 1; counts[i] += 1;
      if (ok) return true;
    }
  }
  return false;
}

function canSevenPairs(counts, laizi, meldCount) {
  if (meldCount > 0) return false;
  let total = laizi, odd = 0;
  for (let i = 0; i < 27; i++) { total += counts[i]; if (counts[i] % 2 === 1) odd++; }
  return total === 14 && laizi >= odd && ((laizi - odd) % 2 === 0);
}

function canPengPengHu(counts, laizi) {
  const needT = () => {
    let n = 0;
    for (let i = 0; i < 27; i++) { const m = counts[i] % 3; if (m === 1) n += 2; else if (m === 2) n += 1; }
    return n;
  };
  if (laizi >= 2 && needT() <= laizi - 2) return true;
  for (let i = 0; i < 27; i++) {
    if (counts[i] >= 2) { counts[i] -= 2; const ok = needT() <= laizi; counts[i] += 2; if (ok) return true; }
    else if (counts[i] === 1 && laizi >= 1) { counts[i] -= 1; const ok = needT() <= laizi - 1; counts[i] += 1; if (ok) return true; }
  }
  return false;
}

function isQingYiSe(handArr, melds) {
  let suit = -1;
  for (const c of handArr) {
    if (c === RED_DRAGON) continue;
    const s = tileSuit(c);
    if (suit === -1) suit = s; else if (suit !== s) return false;
  }
  for (const m of melds) {
    if (m.tile === RED_DRAGON) continue;
    const s = tileSuit(m.tile);
    if (suit === -1) suit = s; else if (suit !== s) return false;
  }
  return suit !== -1;
}

export function checkHu(handArr, melds = [], opts = {}) {
  if (handArr.length % 3 !== 2) return { ok: false, fans: [], basePts: 0 };
  const counts = countTiles(handArr);
  const laizi = counts[RED_DRAGON];
  counts[RED_DRAGON] = 0;

  const fourRed = laizi === 4;
  const sevenP = canSevenPairs(counts, laizi, melds.length);
  const stdHu = canStandardHu(counts, laizi);
  if (!fourRed && !sevenP && !stdHu) return { ok: false, fans: [], basePts: 0 };

  const fans = [];
  let mult = 1;
  if (fourRed) { fans.push('四红中天胡'); mult *= 4; }
  else if (sevenP) { fans.push('七小对'); mult *= 2; }
  else if (canPengPengHu(counts, laizi)) { fans.push('碰碰胡'); mult *= 2; }
  else { fans.push('平胡'); }

  if (!fourRed && isQingYiSe(handArr, melds)) { fans.push('清一色'); mult *= 2; }
  if (laizi === 0) { fans.push('无红中硬胡'); mult *= 2; }
  if (opts.isGangKai) { fans.push('杠上开花'); mult *= 2; }
  if (opts.isQiangGang) { fans.push('抢杠胡'); mult *= 2; }
  return { ok: true, fans, basePts: 2 * mult };
}

export function calcTingTiles(handArr, melds = []) {
  if (handArr.length % 3 !== 1) return [];
  const res = [], test = handArr.slice();
  for (let code = 0; code <= RED_DRAGON; code++) {
    test.push(code);
    if (checkHu(test, melds).ok) res.push(code);
    test.pop();
  }
  return res;
}

/* ==================== 2. 精准红中癞子向听数（Shanten）+ 进张评估 AI ==================== */
// 拆解单门花色得到最多 (面子数, 搭子数) 对集合
const SUIT_SHAPE_MEMO = new Map();
function suitBestMT(cnt9) {
  let key = 0;
  for (let i = 0; i < 9; i++) key = key * 5 + cnt9[i];
  if (key === 0) return [0, 0];
  const hit = SUIT_SHAPE_MEMO.get(key);
  if (hit !== undefined) return hit;

  let first = 0;
  while (first < 9 && cnt9[first] === 0) first++;

  let bestM = 0, bestT = 0;
  const upd = (m, t) => {
    if (m * 2 + t > bestM * 2 + bestT || (m * 2 + t === bestM * 2 + bestT && m > bestM)) {
      bestM = m; bestT = t;
    }
  };

  // 1. 拆刻子
  if (cnt9[first] >= 3) {
    cnt9[first] -= 3; const [m, t] = suitBestMT(cnt9); upd(m + 1, t); cnt9[first] += 3;
  }
  // 2. 拆顺子
  if (first <= 6 && cnt9[first + 1] > 0 && cnt9[first + 2] > 0) {
    cnt9[first]--; cnt9[first + 1]--; cnt9[first + 2]--;
    const [m, t] = suitBestMT(cnt9); upd(m + 1, t);
    cnt9[first]++; cnt9[first + 1]++; cnt9[first + 2]++;
  }
  // 3. 拆对子搭
  if (cnt9[first] >= 2) {
    cnt9[first] -= 2; const [m, t] = suitBestMT(cnt9); upd(m, t + 1); cnt9[first] += 2;
  }
  // 4. 拆两面/边张搭
  if (first <= 7 && cnt9[first + 1] > 0) {
    cnt9[first]--; cnt9[first + 1]--; const [m, t] = suitBestMT(cnt9); upd(m, t + 1); cnt9[first]++; cnt9[first + 1]++;
  }
  // 5. 拆嵌张搭
  if (first <= 6 && cnt9[first + 2] > 0) {
    cnt9[first]--; cnt9[first + 2]--; const [m, t] = suitBestMT(cnt9); upd(m, t + 1); cnt9[first]++; cnt9[first + 2]++;
  }
  // 6. 跳过孤张
  cnt9[first]--; const [m, t] = suitBestMT(cnt9); upd(m, t); cnt9[first]++;

  const res = [bestM, bestT];
  SUIT_SHAPE_MEMO.set(key, res);
  return res;
}

// 计算任意手牌（支持 0~4 红中）的精准向听数（-1=已胡, 0=听牌, 1=一向听...）
export function calcShanten(handArr, meldCount = 0) {
  const counts = countTiles(handArr);
  const laizi = counts[RED_DRAGON];
  counts[RED_DRAGON] = 0;

  // 若手牌已 3k+2 且直接能胡，向听 = -1
  if (handArr.length % 3 === 2) {
    if (laizi === 4 || canSevenPairs(counts, laizi, meldCount) || canStandardHu(counts, laizi)) return -1;
  }

  const needMelds = 4 - meldCount;
  const evalWithoutPair = (remLaizi, hasPair) => {
    let m = 0, t = 0;
    for (let s = 0; s < 3; s++) {
      const sub = new Int8Array(9);
      for (let i = 0; i < 9; i++) sub[i] = counts[s * 9 + i];
      const [sm, st] = suitBestMT(sub);
      m += sm; t += st;
    }
    // 每个红中可直接把 1 搭升级成 1 面子（或 2 红中造 1 面子）
    const usedT = Math.min(t, Math.max(0, needMelds - m));
    let score = m * 2 + usedT + (hasPair ? 1 : 0);
    // 剩余红中每张可降 1 向听（把搭变面子/单变将）
    let shanten = needMelds * 2 - score - remLaizi;
    return Math.max(0, shanten);
  };

  let best = evalWithoutPair(laizi, false);
  // 枚举将牌
  if (laizi >= 2) best = Math.min(best, evalWithoutPair(laizi - 2, true));
  for (let i = 0; i < 27; i++) {
    if (counts[i] >= 2) {
      counts[i] -= 2;
      best = Math.min(best, evalWithoutPair(laizi, true));
      counts[i] += 2;
    } else if (counts[i] === 1 && laizi >= 1) {
      counts[i] -= 1;
      best = Math.min(best, evalWithoutPair(laizi - 1, true));
      counts[i] += 1;
    }
  }

  // 七小对向听数（无副露）
  if (meldCount === 0) {
    let pairs = 0;
    for (let i = 0; i < 27; i++) pairs += Math.floor(counts[i] / 2);
    const sh7 = Math.max(0, 6 - pairs - laizi);
    best = Math.min(best, sh7);
  }
  return best;
}

// 懂行 AI 选出最优弃牌索引：向听最小优先 -> 真实有效进张总量最大 -> 中张好形保留
export function chooseSmartDiscard(handArr, melds = [], seenCounts = null) {
  const n = handArr.length;
  let bestIdx = n - 1;
  let bestShanten = 99;
  let bestUkeire = -1;
  let bestTie = -1e9;

  const tried = new Set();
  for (let i = 0; i < n; i++) {
    const code = handArr[i];
    if (code === RED_DRAGON) continue; // 绝不主动打红中癞子
    if (tried.has(code)) continue;
    tried.add(code);

    const rem = handArr.slice();
    rem.splice(i, 1);
    const sh = calcShanten(rem, melds.length);

    if (sh > bestShanten) continue;

    // 计算有效进张数（若已听牌 sh===0，直接用精确 calcTingTiles！）
    let ukeire = 0;
    if (sh === 0) {
      const tings = calcTingTiles(rem, melds);
      for (const tc of tings) {
        const left = seenCounts ? Math.max(0, 4 - seenCounts[tc]) : 3;
        ukeire += left;
      }
    } else {
      const remC = countTiles(rem);
      for (let draw = 0; draw < 27; draw++) {
        const left = seenCounts ? Math.max(0, 4 - seenCounts[draw]) : Math.max(0, 4 - remC[draw]);
        if (left <= 0) continue;
        // 只试与手牌同门相邻 <=2 的候选进张（高速等价）
        const s = tileSuit(draw), num = tileNum(draw);
        let near = false;
        for (let d = -2; d <= 2; d++) {
          const nn = num + d;
          if (nn >= 1 && nn <= 9 && remC[s * 9 + nn - 1] > 0) { near = true; break; }
        }
        if (!near) continue;
        rem.push(draw);
        if (calcShanten(rem, melds.length) < sh) ukeire += left;
        rem.pop();
      }
    }

    // 细微偏好：优先丢弃边张 1/9，保留中张 3..7
    const dNum = tileNum(code);
    const edgeBonus = (dNum === 1 || dNum === 9) ? 4 : ((dNum === 2 || dNum === 8) ? 2 : 0);
    const tie = edgeBonus + Math.random() * 0.1;

    if (sh < bestShanten || ukeire > bestUkeire || (ukeire === bestUkeire && tie > bestTie)) {
      bestShanten = sh;
      bestUkeire = ukeire;
      bestTie = tie;
      bestIdx = i;
    }
  }
  return bestIdx;
}

// 懂行 AI 决定要不要碰：碰完打出一张后，向听数严格变小或直接听牌才碰！
export function shouldAiPeng(handArr, melds, tile) {
  const beforeSh = calcShanten(handArr, melds.length);
  let rem = 2;
  const after = handArr.filter(t => (t === tile && rem > 0) ? (rem--, false) : true);
  let bestAfterSh = 99;
  for (let i = 0; i < after.length; i++) {
    if (after[i] === RED_DRAGON) continue;
    const tmp = after.slice(); tmp.splice(i, 1);
    bestAfterSh = Math.min(bestAfterSh, calcShanten(tmp, melds.length + 1));
  }
  return bestAfterSh < beforeSh || bestAfterSh === 0;
}
