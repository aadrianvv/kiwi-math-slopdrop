# Exact star-insertion replay for the generalized twisted gap trees

This standalone diagnostic is not used by the proof. Generate all reduced alternating ordered trees with no adjacent nonleaf children, encode the positive root permutation recursively, and include its complement. For each even order \(n=4,6,\ldots,12\), normalize the minimum gap index by reflection, scan the allowed insertion positions for the three exact inequalities of the proof, and then independently check every pair of edges of the resulting cycle by the nested/separated crossing rule. No floating-point numerical tests or private input.

\[
\begin{array}{c|r|r|r}
n&\text{signatures}&b=a+1\text{ works}&\text{non-default necessary}\\\hline
4&6&4&2\\6&70&38&32\\8&948&474&474\\10&14058&6828&7230\\
12&221262&106142&115120
\end{array}
\]

Run using Node, or any modern Javascript interpreter with a console.

```javascript
const memo = new Map([[1, [[1]]]]);
function positive(m) {
  if (memo.has(m)) return memo.get(m);
  const out = [];
  function list(rem, parts, lastNonleaf) {
    if (!rem) {
      if (parts.length < 2) return;
      let pos = 0, root = [];
      for (const child of parts) {
        for (const v of child) root.push(pos + v);
        pos += child.length;
      }
      out.push(root);
      return;
    }
    list(rem - 1, [...parts, [1]], false);
    if (!lastNonleaf) {
      for (let k = 2; k <= rem && k < m; k++) {
        for (const q of positive(k))
          list(rem - k, [...parts, q.map(v => k + 1 - v)], true);
      }
    }
  }
  list(m, [], false);
  memo.set(m, out);
  return out;
}
function check(ok) { if (!ok) throw new Error("failed"); }
function minimum(p, i, j) {
  let v = Infinity;
  for (; i <= j; i++) v = Math.min(v, p[i]);
  return v;
}
function crosses(p, a, b, c, d) {
  if (a === c || a === d || b === c || b === d) return false;
  if (a > b) [a, b] = [b, a];
  if (c > d) [c, d] = [d, c];
  if (a > c) [a, b, c, d] = [c, d, a, b];
  if (b < c) return (p[a] < p[c - 1]) !== (p[b] < p[d - 1]);
  if (d < b) return (p[a] < p[d - 1]) === (p[c] < p[b - 1]);
  return false;
}
function insert(pl) {
  const n = pl.length + 1, m = n / 2;
  let p = [0, ...pl], a = p.indexOf(1);
  if (a > m) { p = [0, ...pl.slice().reverse()]; a = p.indexOf(1); }
  let b = a + 1;
  for (; b <= m + 1; b++) {
    if (p[b - 1] < minimum(p, 1, a - 1) &&
        p[b] < minimum(p, b + m - 1, n - 1) &&
        p[b + m - 2] < minimum(p, a + 1, b - 1)) break;
  }
  check(b <= m + 1);
  const c = b + m - 1;
  const kept = Array.from({length:n}, (_,i)=>i+1).filter(i=>i!==a);
  const star = kept.map((_,i)=>kept[(i*(m-1))%(n-1)]);
  let edges = star.map((v,i)=>[v,star[(i+1)%(n-1)]]);
  edges = edges.filter(e=>!(e.includes(b) && e.includes(c)));
  check(edges.length === n-2);
  edges.push([a,b],[a,c]);
  for (let j=0;j<edges.length;j++)
    for (let k=j+1;k<edges.length;k++)
      check(!crosses(p,...edges[j],...edges[k]));
  return b === a + 1;
}
const expected=[[6,4],[70,38],[948,474],[14058,6828],[221262,106142]];
for (let i=0;i<expected.length;i++) {
  const n=4+2*i;
  let total=0, first=0;
  for (const p of positive(n-1)) for (const q of [p,p.map(v=>n-v)]) {
    total++;
    if (insert(q)) first++;
  }
  check(total===expected[i][0] && first===expected[i][1]);
  console.log(n,total,first,total-first);
}

```