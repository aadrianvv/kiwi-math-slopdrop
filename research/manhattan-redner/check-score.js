// Exact annealed expectations by exhaustive trajectory enumeration.
// All path weights at depth d have denominator 4^d. Known-sign moves
// have integer weight 2, new signs give two branches of weight 1 each.
const depth = Number(process.argv[2] || 9);
if (!Number.isInteger(depth) || depth < 1 || depth > 12)
  throw new Error("choose an integer depth from 1 to 12");
const rows = new Map(), cols = new Map();
const sums = Array.from({length: depth+1}, () => [0n,0n,0n,0n,0n,0n]);
function rec(d,x,y,score,w) {
  const s = sums[d], X = BigInt(x), Y = BigInt(y), S = BigInt(score);
  s[0] += w; s[1] += w*X*S; s[2] += w*S*S;
  s[3] += w*BigInt(rows.size); s[4] += w*X*X; s[5] += w*Y*Y;
  if (d === depth) return;
  for (const axis of [0,1]) {
    const signs = axis ? cols : rows, line = axis ? x : y;
    const advance = (sign, sc, nextW) => rec(d+1, x+(axis?0:sign),
      y+(axis?sign:0),sc,nextW);
    if (signs.has(line)) {
      advance(signs.get(line),score,2n*w);
    } else {
      for (const sign of [-1,1]) {
        signs.set(line,sign);
        advance(sign,score+(axis?0:sign),w);
      }
      signs.delete(line);
    }
  }
}
rec(0,0,0,0,1n);
for (let d=1;d<=depth;d++) {
  const [total, cross, score2, distinct, x2, y2] = sums[d];
  if (total !== 4n**BigInt(d) || 2n*cross !== BigInt(d)*total ||
      score2 !== distinct || x2 !== y2 || 4n*x2*distinct < BigInt(d*d)*total*total)
    throw new Error("identity failed at depth " + d);
}
console.log("Verified the score identities, symmetry and bound through " + depth + " steps.");
