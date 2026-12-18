# Caccetta–Häggkvist triangles for arbitrary abelian two-orbit orientations

Research draft, 18 December 2026. Independently checked in draft; external novelty review pending.

**Theorem.** Let \(D\) be a finite nonempty oriented graph with an abelian automorphism subgroup acting with at most two vertex orbits. Assign each vertex positive weight, constant on each such orbit. If every vertex has out-neighborhood weight at least one third of the total vertex weight, \(D\) has a directed triangle. In particular, the exact \(n/3\) triangle threshold in the 1978 Caccetta–Häggkvist problem holds in this class, even with unequal orbit sizes, both internal orbit digraphs arbitrary, and both cross directions allowed. The constant is asymptotically sharp already for cyclic groups acting with two orbits on nonvertex-transitive examples. No unrestricted or longer-girth conjecture is claimed.

## 1. A small Kneser consequence

Let \(G\) be finite abelian and write additively. Use [Kneser's sumset theorem](https://doi.org/10.1007/BF01186598) in the form \(|X+Y|\ge |X+H|+|Y+H|-|H|\), where \(H\) is the translation stabilizer of \(X+Y\). Let \(A\subset G\setminus\{0\}\) contain no sequence of one, two, or three terms (repetition allowed) with zero sum. Put \(A_0=A\cup\{0\}\) and \(K=\operatorname{Stab}(A_0+A_0)\). Then \(K\) is contained in \(A_0+A_0\) since zero is, and \(A\cap K=\varnothing\) because \(-A\) is disjoint from \(A_0+A_0\). Hence \(|A_0+K|\ge |A|+|K|\). Kneser's bound and the disjoint set \(-A\) give
\[
 |G|\ge |A_0+A_0|+|A|\ge3|A|+|K|>3|A|.
 \tag{1}
\]
This is the standard local Cayley triangle bound (also the triangle case of Hamidoune's vertex-transitive theorem). Apply it both in \(G\) and to \(A\cap H\) inside every subgroup \(H\).

## 2. Two free orbits, including unequal weights

Use two copies of \(G\), of size \(m\) each, with per-vertex weights \(x,y>0\), and denote step sets for internal arrows by \(A\) in the first orbit, \(B\) in the second, cross arrows \(S\) from first to second and \(T\) from second to first. The regular action means that a step \(a\) sends \(g\) to \(g+a\) in the indicated orbit. For contradiction assume no directed triangles in this oriented graph. By (1), \(|A|,|B|<m/3\); nonexistence of zero sums in each set follows from absence of loops, 2-cycles, and triangles. The weighted minimum assumption gives
\[
 x|A|+y|S|\ge m(x+y)/3,\qquad
 y|B|+x|T|\ge m(x+y)/3.
 \tag{2}
\]
Thus \(|S|,|T|>m/3\). Interchange first and second if necessary to assume \(x\ge y\). Then \(y(|S|-m/3)\ge x(m/3-|A|)\ge y(m/3-|A|)\), so
\[
 |A|+|S|\ge 2m/3 .
 \tag{3}
\]

The orientation condition gives \(0\notin S+T\); triangle-freeness gives \(-A\) disjoint from \(S+T\). Indeed a term \(s+t=-a\) closes a mixed three-step directed walk, on three distinct vertices because \(a\ne0\), using two cross steps and one internal step in the first orbit. Put \(H=\operatorname{Stab}(S+T)\), \(h=|H|\). The two excluded sets imply \(S+T\) is disjoint from \(-(A_0+H)\), because \(S+T\) is a union of \(H\)-cosets. Since \(A_0+H\) contains both \(A\) and \(H\), Kneser gives
\[
 \begin{aligned}
 m &\ge |A_0+H|+|S+T|\\
   &\ge |A|+|S+H|+|T+H|-|A\cap H|.
 \end{aligned}
 \tag{4}
\]
By (1) inside \(H\), \(|A\cap H|<h/3\). The number \(|T+H|/h\) is an integer strictly greater than \(m/(3h)\); as \(m/h\) is an integer, this yields \(|T+H|\ge m/3+h/3\). Combining with (3) in (4) gives
\[
 m\ \ge\ 2m/3+m/3+h/3-|A\cap H|\ >\ m ,
\]
a contradiction. The strict, quantized gain is what permits simultaneous internal and cross steps.

## 3. Nonfree actions, one orbit, and sharpness

For an arbitrary abelian subgroup \(G\) with two orbits, write the vertex sets as \(G/H_1\) and \(G/H_2\). Replace each orbit by a free copy of \(G\), and put an arrow between lifts exactly when their quotient vertices have an arrow. If the original per-vertex weight in orbit \(j\) is \(w_j\), assign each lift in that copy weight \(w_j/|H_j|\). The total weights and every out-neighborhood weight are unchanged under lifting. The free lift is itself oriented, and its directed triangle projects to three distinct vertices: every pair of triangle vertices is joined by an arrow, whereas quotient-equal vertices have no arrow. Thus §2 applies also to unequal and nonfree orbits. One orbit reduces to (1) after the same lift.

For asymptotic sharpness let \(G=\mathbb Z/(3k+1)\), \(k\ge2\). In the first orbit set \(A=\{1,\dots,k\}\), in the second \(B=\{1,\dots,k-1\}\), and use \(S=T=\{1,\dots,k\}\) for the crosses. There are no loops or reverse pairs, since the sum of two positive listed residues lies between 2 and \(2k<3k+1\). There is no directed triangle, since its step total lies between 3 and \(3k<3k+1\). The minimum outdegree is \(2k-1\) on \(6k+2\) vertices, and the two different outdegrees make the graph nonvertex-transitive. Its ratio tends to \(1/3\).

## Priority

The target is the triangle instance of Caccetta and Häggkvist, *On minimal digraphs with given girth*, Congressus Numerantium 21 (1978), 181–187. The older vertex-transitive theorem of Hamidoune is not new here. The recent [abelian cyclic-layer result of Davis (December 2026)](https://itsdavis.com/solved-conjectures/results/caccetta-haggkvist/abelian-cyclic-layers/) assumes all arcs go from each layer to the next and proves normalized girth bounds, including unequal layers. In its two-layer case both internal step sets are empty; our theorem can have nonzero independent internal steps and allows different orbit weights but is confined to directed triangles and exactly two or fewer orbits. Neither assertion replaces the other. Searches for abelian two-orbit, bi-Cayley and bicirculant Caccetta–Häggkvist triangle theorems and the current solved-conjectures index did not locate this internal-plus-cross statement.
