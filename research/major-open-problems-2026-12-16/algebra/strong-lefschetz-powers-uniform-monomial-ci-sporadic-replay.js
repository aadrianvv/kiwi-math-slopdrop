// Standalone with Node.js. Full modular rank implies full characteristic-zero rank.
const p = 101;
const mod = x => ((x % p) + p) % p;
function pow(a, b) {
  let r = 1;
  for (; b; b >>= 1, a = mod(a * a))
    if (b & 1) r = mod(r * a);
  return r;
}
const factorial = [1];
for (let i = 1; i <= 12; ++i) factorial[i] = mod(i * factorial[i - 1]);
const invFactorial = factorial.map(a => pow(a, p - 2));
function rank(A) {
  let r = 0;
  for (let j = 0; j < A[0].length && r < A.length; ++j) {
    let v = r;
    while (v < A.length && A[v][j] === 0) ++v;
    if (v === A.length) continue;
    [A[r], A[v]] = [A[v], A[r]];
    const inv = pow(A[r][j], p - 2);
    for (let w = r + 1; w < A.length; ++w) {
      const q = mod(A[w][j] * inv);
      for (let b = j; b < A[0].length; ++b)
        A[w][b] = mod(A[w][b] - q * A[r][b]);
    }
    ++r;
  }
  return r;
}
for (const [d, k] of [[2, 3], [3, 2]]) {
  const N = 3 * (d - 1) + d * (k - 1);
  const B = Array.from({length: N + 1}, () => []);
  for (let x = 0; x < d*k; ++x)
    for (let y = 0; y < d*k; ++y)
      for (let z = 0; z < d*k; ++z)
        if (Math.floor(x/d) + Math.floor(y/d) + Math.floor(z/d) < k)
          B[x+y+z].push([x, y, z]);
  let count = 0;
  for (let i = 0; i < N; ++i) for (let j = i + 1; j <= N; ++j) {
    const M = B[j].map(b => B[i].map(a => {
      const e = b.map((t, q) => t - a[q]);
      if (e.some(t => t < 0)) return 0;
      return mod(e.reduce((u, t) => mod(u * invFactorial[t]), factorial[j-i]));
    }));
    const r = rank(M);
    if (r !== Math.min(B[i].length, B[j].length))
      throw Error(JSON.stringify({d,k,i,j,rank:r}));
    ++count;
  }
  console.log(JSON.stringify({n:3,d,k,hilbert:B.map(b=>b.length),maps:count}));
}
