// Exact independent replay of the signed-pair lemma for all admissible Z/9 permutations.
// Run with Node.js. This is a finite cross-check, not an input to the human proof.
const perms = [[0,1,2],[0,2,1],[1,0,2],[1,2,0],[2,0,1],[2,1,0]];
const histogram = new Map();
let max = -Infinity, count = 0;
for (const a of perms) for (const b of perms) for (const c of perms)
for (const d of perms) for (const e of perms) for (const f of perms) {
  const outputResidue = [a,b,c];
  const outputDigit = [d,e,f];
  const image = Array.from({length: 9}, (_, i) => {
    const r = i % 3, digit = (i-r)/3, s = outputResidue[r][digit];
    return s + 3*outputDigit[s][r];
  });
  let score = 0;
  for (let i=0; i<9; ++i) for (let j=i+1; j<9; ++j) {
    const residue = ((j-i)*(image[j]-image[i])+81) % 9;
    if (residue===4 || residue===5) ++score;
    if (residue===2 || residue===7) --score;
  }
  histogram.set(score, (histogram.get(score) || 0) + 1);
  max = Math.max(max, score);
  ++count;
}
if (count !== 46656 || max !== 6) throw Error("Signed-pair bound did not replay");
console.log(JSON.stringify({count, max, histogram: [...histogram].sort((a,b) => a[0]-b[0])}, null, 2));
