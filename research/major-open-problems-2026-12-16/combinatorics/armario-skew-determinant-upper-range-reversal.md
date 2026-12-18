# The proposed upper-range monotonicity of hot and cold determinants fails

**Exact scope.** Let \(C\) be real skew-symmetric of order \(n\equiv2\pmod4\), with every off-diagonal entry in \(\{-1,1\}\), and let \(M=I+C\). In [Álvarez–Armario–Frau–Gudiel, first posted 28 November 2013, §1 p.4](https://arxiv.org/pdf/1311.7250#page=4), published [Open Mathematics 13 (2015), 16–25, p.19](https://idus.us.es/server/api/core/bitstreams/d572dd30-6576-4bc1-937a-67206c88adf0/content#page=4), the authors conjecture monotonic increase of \(\det(M-I)\) as a function of \(\det M\) within the ranges
\[
[2(n+2)^{n/2-1},\ (2n-2)(n-2)^{n/2-1}],\qquad
[(n+1)^{n/2-1},\ (2n-3)(n-3)^{n/2-1}]
\]
for the hot and cold determinant, respectively. There is a strict reversal at order 26 and a failure of single-valuedness at order 34, both **inside both ranges** and even for skew-type matrices Hadamard-equivalent to dihedral cocyclic matrices. This does not disprove [Cameron–Lin Problem 104](https://cameroncounts.github.io/web/QM/oldprob.html), which only compares the extremizers. Cameron's [2011 notes, §6](https://webspace.maths.qmul.ac.uk/p.j.cameron/csgnotes/conftalk.pdf#page=7) already credit Will Orrick for opposite hot and cold determinant order outside any specified pair of ranges (around \(0.45 n^{n/2}\)); the exact old issue here is the explicitly guarded range, not mere existence of a reversal. Focused searches for a prior violation in that range or in the authors' dihedral class did not locate one. Their own bound-attainment equivalence (Theorem 1.2 in the preprint) and known order-26 attainment are undisturbed.

## 1. Compact explicit examples

For an odd \(m\), indices are in \(\mathbb Z/m\mathbb Z\). Use integers \(s,t\) encoding two first rows: \(a_0=0\), \(a_j=1-2\operatorname{bit}_{j-1}(s)\) for \(1\le j\le(m-1)/2\), \(a_{-j}=-a_j\); \(b_0=1\) and \(b_j=1-2\operatorname{bit}_{j-1}(t)\) for \(1\le j\le m-1\). Let \(A_{ij}=a_{j-i}\), \(B_{ij}=b_{j-i}\), and set
\[
 C=\begin{pmatrix}A&B\\-B^{\mathsf T}&-A\end{pmatrix},\qquad M=I+C .
\]
Skew symmetry and the entry restrictions follow immediately. The exact determinants are:

| \(n\) | \(s\) | \(t\) | \(\det M\) | \(\det C\) |
|---:|---:|---:|---:|---:|
| 26 | 30 | 3917 | 531615731113000960 | 278913107776329009 |
| 26 | 27 | 449 | 549823564212076544 | 276296510756331025 |
| 34 | 134 | 45125 | 42703245865481333884583936 | 24161577870376713317553025 |
| 34 | 61 | 20098 | 42703245865481333884583936 | 24206904866120035441780225 |

At order 26 the hot determinant increases while the cold determinant decreases. At order 34 even the value of the cold determinant is not determined by the hot determinant. All four rows satisfy the strict range tests, replayed below.

## 2. They are in the original cocyclic search class

Represent the dihedral group \(D_{2m}\) of order \(2m\) by \((i,\alpha)\) with \(\alpha\in\{0,1\}\), product \((i,\alpha)(j,\beta)=(i+(-1)^\alpha j,\alpha+\beta\bmod2)\). Set \(d_i=a_i+\mathbf 1_{\{i=0\}}\) and \(f(i,0)=d_i,\ f(i,1)=b_i\). The factor \((-1)^{\alpha\beta}\) is a cocycle pulled back from \(\mathbb Z/2\mathbb Z\); multiply it by the coboundary \(f(g)f(h)f(gh)\). Remove the factors \(f(g),f(h)\) by row and column sign changes in its cocyclic matrix. In the remaining matrix, index top rows by \((-i,0)\), leave bottom rows \((i,1)\), and multiply all bottom rows by \(-1\). Its four entries are now \(d_{j-i},b_{j-i},-b_{i-j},d_{i-j}\), exactly the four blocks of \(I+C\). This establishes Hadamard equivalence to a cocyclic matrix; no equality of the shifted determinant under arbitrary equivalences is claimed or used.

## 3. Exact replay (standalone JavaScript)

The fraction-free determinant routine uses the ordinary Bareiss minor identity and asserts every exact division. It is enough to build the four matrices, not to redo a search.

```js
function det(M) {
  const a = M.map(r => r.map(BigInt)), n = a.length;
  let d = 1n, sign = 1n;
  for (let k = 0; k < n-1; k++) {
    let i = k;
    while (i < n && a[i][k] === 0n) i++;
    if (i === n) return 0n;
    if (i !== k) { [a[i], a[k]] = [a[k], a[i]]; sign = -sign; }
    for (let i = k+1; i < n; i++) for (let j = k+1; j < n; j++) {
      const u = a[k][k]*a[i][j] - a[i][k]*a[k][j];
      if (u%d !== 0n) throw Error("nonexact Bareiss division");
      a[i][j] = u/d;
    }
    d = a[k][k];
  }
  return sign*a[n-1][n-1];
}
function row(m,s,t) {
  const a=[0], b=[1], bit=(u,j)=>(u>>(j-1))&1;
  for (let j=1; j<m; j++) {
    a[j] = j<m/2 ? 1-2*bit(s,j) : -a[m-j];
    b[j] = 1-2*bit(t,j);
  }
  const C=Array.from({length:2*m},(_,i)=>Array.from({length:2*m},(_,j)=>{
    const k=(j-i+2*m)%m;
    return i<m ? (j<m ? a[k] : b[k]) : (j<m ? -b[(m-k)%m] : -a[k]);
  }));
  const M=C.map((r,i)=>r.map((x,j)=>x+Number(i===j)));
  const [h,c]=[det(M),det(C)], n=BigInt(2*m), e=BigInt(m-1);
  if (!(2n*(n+2n)**e<h && h<(2n*n-2n)*(n-2n)**e &&
        (n+1n)**e<c && c<(2n*n-3n)*(n-3n)**e)) throw Error("range");
  return [h,c];
}
const z=[[13,30,3917],[13,27,449],[17,134,45125],[17,61,20098]]
  .map(args=>row(...args));
if (!(z[0][0]<z[1][0] && z[0][1]>z[1][1] &&
      z[2][0]===z[3][0] && z[2][1]!==z[3][1])) throw Error("comparison");
for (const r of z) console.log(r.map(String).join(" "));
```
