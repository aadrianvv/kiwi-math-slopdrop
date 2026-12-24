/*
 * Independent finite check for the type-two unimodality manuscript.
 * Run with Node.js. The finite enumeration is a check, not the proof.
 */
import assert from "node:assert/strict";

function coefficients(vector) {
  let p = [1];
  for (const a of vector) {
    const next = new Array(p.length + a).fill(0);
    for (let i = 0; i < p.length; i++) {
      for (let j = 0; j <= a; j++) next[i + j] += p[i];
    }
    p = next;
  }
  return p;
}

function drop(p, k) {
  return 2 * k < p.length - 1 ? 0 : (p[k] ?? 0) - (p[k + 1] ?? 0);
}

function vectors(d, e, prefix = [], out = []) {
  if (d === 1) {
    out.push([...prefix, e]);
  } else {
    for (let a = 0; a <= e; a++) vectors(d - 1, e - a, [...prefix, a], out);
  }
  return out;
}

let increments = 0, pairs = 0, plateauSteps = 0;
for (let d = 1; d <= 6; d++) for (let e = 0; e <= 13; e++) {
  for (const v of vectors(d, e)) {
    const p = coefficients(v);
    for (let k = 0; k <= e; k++) {
      assert(drop(p, k) ** 2 >= drop(p, k - 1) * drop(p, k + 1));
    }
    for (let i = 0; i < d; i++) {
      const w = v.slice();
      w[i]++;
      const q = coefficients(w);
      for (let k = 0; k <= e; k++) for (let l = k + 1; l <= e + 1; l++) {
        assert(drop(p, k) * drop(q, l) >= drop(p, l) * drop(q, k));
      }
      increments++;
    }
  }
}

for (let d = 2; d <= 5; d++) for (let e = 1; e <= 10; e++) {
  const vv = vectors(d, e), pp = vv.map(coefficients);
  for (let i = 0; i < vv.length; i++) for (let j = 0; j < i; j++) {
    const c = coefficients(vv[i].map((x, w) => Math.min(x, vv[j][w])));
    const h = pp[i].map((x, k) => x + pp[j][k] - (c[k] ?? 0));
    let fell = false, flat = false;
    for (let k = 0; k < e; k++) {
      if (h[k + 1] < h[k]) fell = true;
      else if (h[k + 1] > h[k]) assert(!fell && !flat);
      else {
        assert(!fell);
        flat = true;
        plateauSteps++;
      }
    }
    pairs++;
  }
}
assert.deepEqual({ increments, pairs, plateauSteps },
  { increments: 217056, pairs: 1062853, plateauSteps: 542990 });
console.log(JSON.stringify({ increments, pairs, plateauSteps }));
