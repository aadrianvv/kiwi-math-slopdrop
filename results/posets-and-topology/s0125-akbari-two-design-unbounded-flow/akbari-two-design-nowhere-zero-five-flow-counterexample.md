# A simple 2-design with no nowhere-zero 5-flow

**Result.** There is a simple \(2\)-\((62,31,1266630)\) design, with \(5150962\) distinct blocks, for which every integral zero-sum flow has its value on a specified block divisible by 5. In particular it has no zero-sum flow with all block values in \(\{\pm1,\pm2,\pm3,\pm4\}\). This gives a negative answer to [Akbari–Khosrovshahi–Mofidi, BCC22.1 (posed 2009), PDF p.2](https://webspace.maths.qmul.ac.uk/p.j.cameron/preprints/prob22.pdf#page=2) and the same conjecture in [Akbari et al., *Zero-sum flows in designs*, J. Combin. Des. 19 (2011), 355–364](https://doi.org/10.1002/jcd.20289), restated as [Conjecture 1.2 of their subsequent Steiner systems paper, PDF p.2](https://arxiv.org/pdf/2101.00867#page=2). The old theorem on existence of some nonzero integral flow is not contradicted. The construction uses a high-index 2-design, not a Steiner system, nor does it address the separate 3-flow conjecture for Steiner triple systems. Searches for later general zero-sum 5-flow work, counterexamples to the non-symmetric design conjecture and the exact topic in both repositories found no matching result.

## 1. One modular obstruction

For a family of blocks of a common size \(k\), an integral zero-sum flow \(f\) has \(\sum_C f(C)=0\), by summing the incidence equations over all points and dividing by \(k\). More directly, if one block \(B\) has size prime to 5 and every other block \(C\) has \(|B\cap C|\) divisible by 5, then the incidence equations at the points of \(B\) give
\[
 0=\sum_C |B\cap C|f(C)\equiv |B|f(B)\pmod 5.
\]
Thus \(f(B)\) is divisible by 5; the problem is to construct a nonsymmetric simple design with that intersection pattern.

## 2. The orbit construction and exact pair counts

Let \(B,W\) be disjoint labeled copies of \(\mathbb F_{31}\). Set \(H=\operatorname{AGL}(1,31)\), the affine maps \(x\mapsto ax+b\) with \(a\ne0\). Its order is \(930\), and it is sharply 2-transitive. For subsets \(A,A'\subset\mathbb F_{31}\) of size \(t\), an orbit of cross blocks consists of all
\[
   (gA)_B\ \cup\ (W\setminus (g'A')_W),\qquad (g,g')\in H\times H.
\]
It has \(N=31^2 S\) distinct blocks, where \(S=900/(hh')\) and \(h,h'\) are the two stabilizer orders. Include the two monochromatic blocks \(B,W\) once each. All further blocks are the distinct cross orbits specified below. A multiplicity in the table means the number of *different* product orbits, never multiple copies of a block.

For \(h>1\) let \(D_{t,h}\) be the union of the first \(\lfloor t/h\rfloor\) cosets \(3^j\langle3^{30/h}\rangle\), in increasing order of \(j\), starting at \(j=0\); add \(0\) exactly when \(t\equiv1\bmod h\). Every pair \((t,h)\) used with \(h>1\) has \(t\bmod h\in\{0,1\}\). The element \(3\) is primitive, since its powers at exponents \(15,10,6\) are \(30,25,16\) respectively. Stabilizers have no nonidentity translation, since such a translation on the prime field is transitive and each subset here is proper nonempty. Consequently the multiplier homomorphism is injective on any stabilizer and the stabilizer is abelian. Here it contains the scalar group of order \(h\); commuting with any nonidentity scalar forces the translation part to be zero. Only that scalar group preserves the indicated initial coset interval: a nonempty proper interval in the cyclic quotient has a unique entry boundary, and the only full-quotient case used is \(t=h=30\). Thus the stabilizer order is exactly \(h\).

For the order-one choices use
\[
 A_1=\{0,\ldots,13,15\},\qquad A_2=\{0,\ldots,13,16\},
 \qquad C=\{0,\ldots,18,20\},
\]
where the first two sets mean \(\{0,1,\ldots,13\}\) plus the displayed last element, and similarly for \(C\). Their cyclic difference counts \(s\mapsto |A\cap(A+s)|\) on nonzero \(s\) have maxima respectively \(13,13,18\), achieved only at \(\{\pm1,\pm2\},\{\pm1\},\{\pm1,\pm2\}\), as seen by counting overlaps of the initial interval and its last isolated point. Any stabilizing multiplier is therefore \(1\) or \(-1\). Nonidentity translations are impossible. A reflection would swap the endpoints of each set's unique largest cyclic gap, and then sends \(1\) to a missing point (respectively \(14,15,19\)). So each stabilizer is trivial, and \(A_1,A_2\) are in different \(H\)-orbits since their maxima have different multiplicities.

The following rows specify all cross orbits. Products in a single table cell mean use all indicated pairs (for example, four order-one products at \(t=15\)). The last two columns are the net pair-count differences from that row, intra-\(B\) minus mixed and intra-\(W\) minus mixed, respectively.

| \(t\) | First-coordinate representative(s) | Second-coordinate representative(s), before complement | Number of orbits | Total \(S\) | BB−BW | WW−BW |
|---:|:---|:---|---:|---:|---:|---:|
| 10 | \(D_{10,10}\) | \(D_{10,5}\) | 1 | 18 | −2106 | 4032 |
| 10 | \(D_{10,3}\) | \(D_{10,3}\) | 1 | 100 | −11700 | 22400 |
| 15 | \(D_{15,3}\) | \(A_1,A_2\) | 2 | 600 | −13800 | 4800 |
| 15 | \(D_{15,2}\) | \(A_1\) | 1 | 450 | −10350 | 3600 |
| 15 | \(A_1,A_2\) | \(A_1,A_2\) | 4 | 3600 | −82800 | 28800 |
| 20 | \(D_{20,5}\) | \(D_{20,5}\) | 1 | 36 | 6216 | −3828 |
| 20 | \(D_{20,10}\) | \(C\) | 1 | 90 | 15540 | −9570 |
| 20 | \(D_{20,5}\) | \(C\) | 1 | 180 | 31080 | −19140 |
| 20 | \(D_{20,2}\) | \(D_{20,2}\) | 1 | 225 | 38850 | −23925 |
| 25 | \(D_{25,5}\) | \(D_{25,3}\) | 1 | 60 | 28200 | −7140 |
| 30 | \(D_{30,30}\) | \(D_{30,30}\) | 1 | 1 | 869 | −30 |

The product orbits are pairwise distinct: different \(t\)'s are distinct, and within a \(t\) the ordered pair of stabilizer orders distinguishes every row; the multi-orbit rows use the distinct \(A_1,A_2\) orbits. Complementing in the second half commutes with its affine action and so does not affect this test.

For \(N\) blocks in a row, transitivity makes its counts constant on each of the three pair types. Double count the occurrences of each type to obtain
\[
 BB=\frac{Nt(t-1)}{31\cdot30},\qquad BW=\frac{Nt(31-t)}{31^2},\qquad
 WW=\frac{N(31-t)(30-t)}{31\cdot30}.
\]
The last two columns sum to \((-1,-1)\), and adding \(B,W\) makes both differences zero. Summing \(BW\) gives \(1266630\), and \(2+31^2\sum S=5150962\). Thus the construction really is a simple 2-design with more blocks than points. Each cross block has intersection with \(B\) divisible by 5 and \(W\) has empty intersection; \(B\) has size 31. Section 1 therefore proves the assertion.

## 3. Standalone exact replay

The following JavaScript checks the stabilizer orders, counts affine orbits as needed, proves product orbit distinctness by minimum orbit masks, and recomputes all pair counts. It does not enumerate the five million blocks, and uses no floating-point approximation (all intermediates are integers below \(2^{53}\); divisions are explicitly tested). Output: `PASS: 15 distinct cross orbits; b=5150962; lambda=1266630`.

```javascript
const q = 31, mod = x => x % q;
const check = (test, why) => { if (!test) throw Error(why); };
const interval = n => Array.from({length:n}, (_,i)=>i);
const pow = [1];
for (let j=1; j<30; ++j) pow.push(mod(3*pow[j-1]));
check(new Set(pow).size === 30, 'primitive element');
const D = (t,h) => {
  check(30 % h === 0 && t % h <= 1, 'coset recipe');
  const a = t % h ? [0] : [];
  for (let j=0; j<Math.floor(t/h); ++j)
    for (let z=0; z<h; ++z) a.push(pow[j+(30/h)*z]);
  return [a,h];
};
const A1=[interval(14).concat(15),1], A2=[interval(14).concat(16),1];
const C=[interval(19).concat(20),1], As=[A1,A2];
const rows=[
  [10,[D(10,10)],[D(10,5)]], [10,[D(10,3)],[D(10,3)]],
  [15,[D(15,3)],As], [15,[D(15,2)],[A1]], [15,As,As],
  [20,[D(20,5)],[D(20,5)]], [20,[D(20,10)],[C]],
  [20,[D(20,5)],[C]], [20,[D(20,2)],[D(20,2)]],
  [25,[D(25,5)],[D(25,3)]], [30,[D(30,30)],[D(30,30)]],
];
function info(pair,t) {
  const [set,h] = pair;
  check(set.length === t && new Set(set).size === t, 'distinct representative entries');
  const masks=new Set();
  for (let a=1; a<q; ++a) for (let b=0; b<q; ++b)
    masks.add(set.reduce((m,x)=>m|(1<<mod(a*x+b)),0));
  check(h*masks.size === q*(q-1), 'stabilizer order');
  return [Math.min(...masks),masks.size];
}
const seen=new Set(), exactDiv=(a,b)=>{
  check(Number.isSafeInteger(a) && a % b === 0, 'exact division');
  return a/b;
};
let BB=1, BW=0, WW=1, blocks=2;
for (const [t,L,R] of rows) for (const left of L) for (const right of R) {
  const [u,x]=info(left,t), [v,y]=info(right,t), N=x*y;
  const key=[t,u,v].join(':');
  check(!seen.has(key) && t % 5 === 0, 'distinct product orbit and mod-5 condition');
  seen.add(key);
  BB+=exactDiv(N*t*(t-1),q*(q-1));
  BW+=exactDiv(N*t*(q-t),q*q);
  WW+=exactDiv(N*(q-t)*(q-t-1),q*(q-1));
  blocks+=N;
}
check(BB===1266630 && BW===BB && WW===BB && blocks===5150962 && seen.size===15, 'totals');
console.log('PASS: '+seen.size+' distinct cross orbits; b='+blocks+'; lambda='+BB);
```
