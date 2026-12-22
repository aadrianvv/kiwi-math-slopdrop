# Johnson’s two uniqueness questions for incidence digraphs

[P. D. Johnson Jr., *Unordered Love in Infinite Directed Graphs* (1992), p. 756](https://pdfs.semanticscholar.org/1b86/b82ecdd5b6be2980b2bb6aa70a91c7551044.pdf#page=4), asks in Problem 2 if any projective plane has only self-converse associated digraphs, and in Problem 3 whether any plane has just one loopless associated digraph up to isomorphism. The answers are **yes, precisely the Fano plane**, and **no, for every projective plane**, respectively. The scope is Johnson's loopless association of Theorem 2, not just oriented associations. This is a companion to the separate orientation theorem for Problem 1.

## 1. Associated digraphs and correlations

For a plane with point and line sets \(\mathcal P,\mathcal L\), consider a nonincident bijection \(f:\mathcal P\to\mathcal L\), meaning \(p\notin f(p)\) for every \(p\). The associated loopless digraph \(D_f\) has arc \(p\to x\) when \(x\in f(p)\). Conversely all loopless digraphs associated to the given plane in Johnson's sense can be written this way after identifying the associated plane with it. The lines are recovered as the out-neighborhoods. Thus any isomorphism \(D_f\to D_g\) is a collineation of the original plane on points, and each isomorphism class contains at most \(|\operatorname{Aut}(\mathcal P,\mathcal L)|\) bijections.

Suppose a point permutation \(h\) identifies \(D_f\) with its converse. Define maps \(\alpha:\mathcal P\to\mathcal L,\ \beta:\mathcal L\to\mathcal P\) by \(\alpha=f h,\ \beta=h f^{-1}\). Then \(x\in f(p)\) iff \(h(p)\in f(h(x))\), i.e. iff \(\beta(f(p))\in\alpha(x)\). Hence \((\alpha,\beta)\) is a correlation (an incidence-reversing bijection of points and lines) and
\[
 h^2=\beta\alpha,\qquad f=\beta^{-1}h.                         \tag{1}
\]
There are either no correlations or exactly as many as collineations, because composition with the inverse of one fixed correlation gives a collineation bijectively. So it suffices to bound the number of roots \(h^2=\sigma\) of a fixed permutation.

On \(N\) objects this number is at most \(I_N\), the number of involutions, including the identity. Indeed \(h\) commutes with \(\sigma\), so its action on the cycles of \(\sigma\) fixes cycles or pairs cycles of equal length. On a fixed cycle of length \(a\), \(h\) is a power of \(\sigma\), and the root equation forces \(2j=1\bmod a\) for its exponent: either there is a unique choice (\(a\) odd) or no choice. On a paired set of cycles, choose the first cycle by a fixed total order of their supports. Encode \(h\) by the involution agreeing with the map \(h\) from this first cycle to its mate, and with its inverse in the opposite direction; make the involution fix all points of fixed cycles. This is injective, since on paired cycles the equation \(h^2=\sigma\) recovers the omitted direction. Consequently at most \(|\operatorname{Aut}(\mathcal P,\mathcal L)|I_N\) nonincident bijections can be self-converse.

## 2. Finite planes of order at least four

Let \(q\ge4\), \(N=q^2+q+1\). Fixing a line pointwise and two distinct points \(A,B\) off that line forces a collineation to be the identity: each other point outside \(AB\) recovers from \(A,B\) and its two projections onto the fixed line, and each point of \(AB\) then recovers using one known point outside \(AB\) and the fixed line. Therefore
\[
 |\operatorname{Aut}(\mathcal P,\mathcal L)|\le G_q
 :=N(q+1)!\,q^2(q^2-1).                                      \tag{2}
\]
The nonincidence matrix has each row and column sum \(q^2\), so the van der Waerden permanent lower bound for doubly stochastic matrices gives at least \(N!(q^2/N)^N\) nonincident bijections. We prove
\[
 N!(q^2/N)^N>G_q I_N.                                        \tag{3}
\]
This yields a non-self-converse digraph by (1), and more than one isomorphism class by (2).

The cases \(q=4,5\) can be checked in integers by multiplying both sides by \(N^N\) and using \(I_0=I_1=1,\ I_a=I_{a-1}+(a-1)I_{a-2}\); there are \(I_{21}=119952692896\) and \(I_{31}=3666624057550245376\), with integer floors of the ratios left/right equal to \(2\) and \(212734\). For all \(q\ge6\), \(I_N/N!=[z^N]\exp(z+z^2/2)\le N^{-N/2}\exp(\sqrt N+N/2)\) by evaluating the positive series at \(\sqrt N\). Also
\[
 (q^2/N)^N\ge e^{-(q+1)N/q^2}\ge e^{-q-3},
 \qquad G_q\le(q+1)^{q+7}.
\]
Using \(N\ge q^2,\ \sqrt N\le q+1,\ \log(q+1)\le\log q+1/q\), the log ratio in (3) is at least
\[
 (q^2-q-7)\log q-q^2/2-2q-5-7/q.
\]
Using \(\log q\ge\log6>7/4\) makes this lower bound positive at \(q=6\) and increasing thereafter, as seen directly from the resulting quadratic minus \(7/q\).

## 3. Orders two and three

The classical unique planes of orders \(2,3\) [have the constructions and uniqueness proofs given here](https://people.math.harvard.edu/~elkies/M155.15/notes.html). Use point labels modulo \(7,13\), respectively, with line \(j\) consisting of \(j+D_0\) for \(D_0=\{1,2,4\},\{0,1,3,9\}\), respectively. The ordered differences of distinct elements exhaust the nonzero residues, so these are projective planes. A label list \(f\) specifies line \(f(i)\) at each point \(i\).

For order two the identity label list gives no digons, while \(f=(4,5,6,3,1,2,0)\) is loopless and gives seven digons; thus the associated digraph is not unique. The following exhaustive finite check proves that **every** loopless assignment is self-converse. Here backtracking first enumerates exactly all bijective nonincident label lists. The inner backtrack is an exact isomorphism test to the transpose; when assigning the image of \(i\), it checks both orientations between \(i\) and each previously assigned vertex. Loops are absent in both digraphs. At completion every ordered pair has been checked.

~~~js
const n = 7, D = [1, 2, 4], f = [];
const incident = (v, line) => D.includes((v - line + n) % n);
let count = 0, self = 0;
const histogram = new Map();
function compareToConverse(A) {
  const h = [];
  function descend(i, used) {
    if (i === n) return true;
    for (let j = 0; j < n; ++j) if (!(used & (1 << j))) {
      let yes = true;
      for (let k = 0; k < i; ++k)
        if (A[i][k] !== A[h[k]][j] || A[k][i] !== A[j][h[k]]) { yes = false; break; }
      if (yes) { h[i] = j; if (descend(i + 1, used | (1 << j))) return true; }
    }
    return false;
  }
  return descend(0, 0);
}
function visit(i, used) {
  if (i === n) {
    ++count;
    const A = f.map(line => Array.from({length: n}, (_, v) => incident(v, line)));
    if (compareToConverse(A)) ++self;
    let digons = 0;
    for (let a = 0; a < n; ++a) for (let b = a + 1; b < n; ++b)
      digons += Number(A[a][b] && A[b][a]);
    histogram.set(digons, (histogram.get(digons) || 0) + 1);
    return;
  }
  for (let line = 0; line < n; ++line) if (!(used & (1 << line)) && !incident(i, line)) {
    f[i] = line; visit(i + 1, used | (1 << line));
  }
}
visit(0, 0);
if (count !== 144 || self !== 144) throw Error('replay mismatch');
console.log(count, self, [...histogram].sort((a,b) => a[0]-b[0]));
// 144 144 [[0,8],[3,56],[6,56],[7,24]]
~~~

For order three, the line assignment \(f(i)=i+1\bmod13\) has no digon, since \(\{1,2,4,10\}\) does not meet its negative. On the other hand
\[
 f=(1,2,0,4,5,3,7,8,9,11,6,12,10)
\]
is loopless and not self-converse. In fact the digon-degrees in point order are
\[
 (1,1,2,1,1,2,1,1,0,1,1,1,1).
\]
Using the translation rule for lines, exactly three arcs go from a vertex of digon-degree zero to one of degree one, whereas four go in the opposite direction. Digon-degree is unchanged under reversing all arcs, so these two unequal counts obstruct a self-converse isomorphism. The two order-three digraphs cannot be isomorphic because they have different total digon counts.

## 4. Every infinite plane

For non-uniqueness, there is a loopless realization with no finite directed cycle and one with a digon, by the finite-seed extension in the companion: in an infinite plane a partial nonincident assignment can be extended by alternately choosing a new line avoiding all earlier assigned points or a new point avoiding all earlier assigned lines. The last point on any finite directed cycle would violate one of these two local choices unless the cycle was entirely within the seed. For a digon seed choose two points and, for each, assign a line through the other point but not itself.

For failure of universal self-converseness, choose five points \(p,q,r,s,t\) with no three collinear, possible by avoiding the finitely many lines determined by any previously chosen points. Prescribe exactly the directed arcs of the two cycles \(p\leftrightarrow q,\ r\to s\to t\to r\) induced on these points, and one cross arc \(p\to r\). Give \(p\) the line \(qr\) to produce its two targets; for each other chosen point choose a distinct line through its prescribed single target and none of the other four selected points. Those choices exclude only finitely many lines in the relevant infinite pencil. Apply the same finite-seed extension. The only nonsingleton strongly connected components are the two- and three-vertex cycles, since every finite directed cycle lies within the seed (a vertex in a nonsingleton strongly connected component lies on a finite directed cycle). The size-two component reaches the size-three component, but not conversely. This is reversed in the converse digraph and is invariant under isomorphism since the two component sizes distinguish them. So this realization is not self-converse.

These give the stated answers for all finite and infinite nondegenerate projective planes in Johnson's scope. Targeted searches for the original title, the exact Johnson questions and projective-plane digraph self-converseness did not locate an earlier answer to either original question. General plane counting and van der Waerden are ingredients, not novelty claims. Neither answer asserts a classification restricted to the oriented digraphs in Problem 1.
