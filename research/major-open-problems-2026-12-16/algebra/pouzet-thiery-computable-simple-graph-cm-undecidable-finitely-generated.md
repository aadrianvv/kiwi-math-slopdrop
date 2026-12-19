# Cohen–Macaulayness is undecidable from a computable simple graph, even with finite generation promised

**Theorem.** There is no uniform decision algorithm for Cohen–Macaulayness of characteristic-zero age algebras from a computable simple-graph adjacency relation, even promised that the age algebra is finitely generated and the graph is isomorphic to one of two fixed graphs. Both graphs below are cellular and have finite minimal monomorphic decompositions. This gives a raw-input boundary for the [effective finite-cellular decision](pouzet-thiery-cellular-graph-age-algebra-cohen-macaulay-decision.md), not an obstruction when a finite cellular description is supplied.

## 1. Two fixed graphs

The positive graph \(H\) is the infinite clique plus one isolated vertex. With clique variable \(y\) and isolated marker \(z\), the marked ring is \(k[y,z]/(z^2)\). The unmarked singleton is \(s=y+z\); in each degree \(n\ge2\) the two types are the clique and the clique on \(n-1\) vertices with the extra isolate. Consequently the age algebra is
\[
                        k[s]\ \oplus\ zy\,k[s].
\]
Indeed \(zy\,s^{n-2}=z y^{n-1}\), and \(s^n=y^n+nzy^{n-1}\). It is free finite of rank two over \(k[s]\), hence Cohen–Macaulay.

The negative graph \(G\) is the disjoint union of an infinite star and an infinite clique. Use \(x,y,z\) for the leaves, clique and center, respectively, in the factorial-normalized marked ring \(k[x,y,z]/(z^2)\). Recall that an indicator sum over count vectors has monomials \(x^a y^b z^c/(a!b!c!)\); this realization carries the subset-product convolution to ordinary multiplication with \(z^2=0\). Restricting to the center-free graph gives a surjective age-algebra map onto
\[
                 A_0=k[s,p,y^3], \qquad s=x+y,\quad p=y^2 .
\]
This is the classical [Pouzet–Thiéry Part I, Example A.3](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf#page=25) (not their non-finitely-generated star-plus-independent example). Directly, the count vectors with \(b\ge2\) are distinguished individually and all vectors with \(b\le1\) of each degree give the same independent graph. Subtracting the \(b\ge2\) terms from \(s^n/n!\) gives its independent-type indicator; \(x^a y^b=(s-y)^a y^b\) for \(b\ge2\) lies in the displayed ring. The free \(k[s,p]\)-basis is \(1,y^3\).

The kernel \(J\) consists exactly of \(z(x^2,xy^2)k[x,y]\). Indeed a marked center-containing count \((a,b,1)\) with \(a\ge2\) has a noncomplete star component and determines \(a,b\) uniquely. When \(a=1,b\ge2\) it has two nontrivial clique components, again determining its counts. None of these types is realized without the center. All remaining center-containing counts are a single clique with isolates, hence already realized without the center.

Lift \(s,p\) to \(s+z\) and \(y^2+2xz\), the singleton and twice the edge indicator. They freely generate a polynomial subalgebra \(P\), since their images in \(A_0\) are independent. Their action on \(J\) is that of \(s,p\), because \(z^2=0\). Thus \(J\), up to a degree shift by two, is the \(k[s,p]\)-module
\[
                  I=(x,p)\,k[x,y]\subset k[x,y],\qquad x=s-y .
\]
The ambient ring has free \(k[s,p]\)-basis \(1,y\); \(I\) has rank two because it contains \(p\,k[x,y]\). It requires three homogeneous generators \(x,p,yx\): these suffice since \(py=ps-px\), and \(p,yx=sy-p\) are independent in degree two modulo the sole degree-two contribution \(sx\) from positive parameters. The exact sequence \(0\to J\to A(G)\to A_0\to0\) splits as a graded \(P\)-module since \(A_0\) is free. Hence \(A(G)\) is finite of rank four over this polynomial parameter ring but needs five generators, so it is not Cohen–Macaulay. The same calculation gives \(H_{A(G)}(t)=(1+2t^3+2t^4-t^6)/[(1-t)(1-t^2)]\); no Cohen–Macaulayness claim is inferred from finite generation.

## 2. Bounded simulations give exact adjacency

For a machine, take one permanent vertex \(z\), infinitely many permanent clique vertices, and candidates indexed by \(t\ge1\). Place candidate \(t\) in the leaf class if the machine has halted by step \(t\), and otherwise in the clique class. Distinct clique-class vertices are adjacent, and the only other edges join \(z\) to leaf-class vertices. This is a uniform computable simple graph: determining the class of any named vertex uses at most its finite index in machine steps. If there is no halt the graph is \(H\). If a halt occurs, all sufficiently late candidates are leaves, and the finitely many earlier candidates are absorbed into the permanent infinite clique, so the graph is exactly \(G\) up to isomorphism. In both cases its age algebra is finitely generated; the Cohen–Macaulay answer distinguishes halting from nonhalting.

The distinction from the [countable-signature/unknown-capacity examples](pouzet-thiery-age-algebra-cohen-macaulay-effective-input-boundaries.md) is that the entire relation here is ordinary simple adjacency, with no supplied colors or unbounded arities. The standard non-Cohen–Macaulay permutation-groupoid example of [Pouzet–Thiéry, Part I, Example A.19](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v20i2p1/pdf#page=29) is a different construction.
