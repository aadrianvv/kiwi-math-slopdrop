# Two scoped results for Adin's cubical h-vector question

Use the unnormalized long cubical \(h\)-polynomial \(H_X(x)\) of a finite pure \(d\)-dimensional cubical complex, \(H_X(0)=2^d\), and the short polynomial \(S_X(x)=\sum_{i=0}^d f_i(X)(2x)^i(1-x)^{d-i}\). Thus
\[
(1+x)H_X(x)=2^d+x S_X(x)+(-2)^d\widetilde\chi(X)x^{d+2}.
\]
The following are two distinct scopes of [Adin's question](https://doi.org/10.1016/S0012-365X(96)83003-2), posed as part (a) of [Stanley 1999, Problem 8](https://math.mit.edu/~rstan/papers/problems.pdf#page=10). Neither proves general nonnegativity or the cubical generalized lower bound conjecture.

1. For finite CAT(0) Cohen–Macaulay cubical complexes over any field, all long cubical \(h\)-entries are nonnegative. More precisely their \(h\)-polynomials in dimension \(d\) are exactly the transforms
\[
2^d+\sum_{j=1}^d2^{d-j}h_j(\Delta)x(1+x)^{j-1}
\tag{1}
\]
as \(\Delta\) ranges over flag Cohen–Macaulay simplicial complexes of dimension \(d-1\). This is an unadvertised corollary of two Rowlands theorems plus the long/short relation, not a new proof of Rowlands's crossing-complex results.
2. In every ridge-connected pure \(d\)-dimensional cubical complex (\(d\ge1\)), the long coefficient \(h_2(X)\) is nonnegative, with an exact increment formula below. Under the standard common-face intersection condition for any two cells, equality holds precisely for complexes made by successively attaching a new \(d\)-cube along a single existing ridge and introducing all opposite vertices as new. Such attachments may branch along an already used ridge; equality does **not** assert the complex is a ball. No topological assumption stronger than ridge connectivity is used for this assertion.

**Previous scope.** Adin proves nonnegativity for shellable cubical complexes. [Athanasiadis 2011, Corollary 1.2](https://arxiv.org/pdf/1105.3148#page=3) gives nonnegativity of the penultimate long entry for every Cohen–Macaulay cubical poset and notes the terminal entry is immediate. The known cubical lower bound conjecture asks for \(h_2\ge h_1\) on cubical polytopes, a different and stronger inequality than Result 2. Hetyei [1996, §4](https://fpsac-archive.github.io/FPSAC96/ARTICLES/26Hetyei.pdf#page=9) treats long-\(h\) positivity for cubicalizations of simplicial spheres (see also Athanasiadis's reference to cubicalizations of simplicial complexes); this concerns an interval subdivision, not an arbitrary finite CAT(0) cube complex. The repository's earlier [facewise cube-map theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/cubical-long-h/PROOF.md) already implies the CAT(0) nonnegativity in Result 1 via the hyperplane-coordinate embedding, so nonnegativity on that scope is not a new claim here. Searches did not locate the exact transform (1), the coefficient-ratio refinement below, or the ridge equality classification in Result 2. Credit for the CAT(0) structural inputs goes to Rowlands as below.

## 1. CAT(0) crossing-complex transform

Let \(\Delta=\operatorname{Cross}(X)\). [Rowlands 2023, Theorem 3.5](https://arxiv.org/pdf/2004.12517#page=12) gives
\[
f_X(t)=f_\Delta(1+t),\qquad f_X(t)=\sum_{i=0}^d f_i(X)t^i,\quad
f_\Delta(t)=\sum_{j=0}^d f_{j-1}(\Delta)t^j.
\]
Here the simplicial polynomial counts the empty face and the cubical one counts nonempty cells only. [Rowlands 2024, Theorem 33(a)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i1p12/pdf/#page=26) gives exactly that \(X\) is Cohen–Macaulay if and only if \(\Delta\) is, over the given coefficients. In particular \(\dim\Delta=d-1\). Substituting \(t=2x/(1-x)\) into the \(f\)-relation and using the usual simplicial \(f/h\) change of variables yields
\[
S_X(x)=(1-x)^d f_\Delta((1+x)/(1-x))
=2^d h_\Delta((1+x)/2).
\]
Since \(X\) is contractible, the reduced Euler term in the long/short relation vanishes. Using \(h_0(\Delta)=1\) gives (1). Simplicial Cohen–Macaulayness makes the \(h_j(\Delta)\) nonnegative, so every basis polynomial on the right has nonnegative coefficients.

For the converse description of the entire set, Rowlands's cubical cone construction (equivalently, a PIP with no strict comparabilities and inconsistent pairs the nonedges of the \(1\)-skeleton) realizes **every** flag complex as the crossing complex of a finite CAT(0) cubical complex. Apply his same CM equivalence to the cone, and (1) realizes its transformed vector. This is a face-invariant consequence of the cited crossing-complex theorems. As one extra consequence of the formula, \([x^i]H_X/\binom{d-1}{i-1}\), \(1\le i\le d\), is nonincreasing: each summand in (1) has this property by the binomial ratio, including zero tail coefficients.

## 2. Exact ridge increment and equality

A ridge is a \((d-1)\)-face. Order the facets in a connected traversal of the dual ridge graph, so every facet after the first shares some ridge \(R\) with the union of those previously present. In particular this ordering exists for a Cohen–Macaulay cubical face poset: its barycentric order complex is pure and strongly facet-connected by Cohen–Macaulayness, and a chain of adjacent maximal flags projects to a ridge-adjacent walk whenever its top cell changes.

The long/short relation gives
\[
h_1=f_0-2^d,\qquad h_2=2 f_1-(d+1)f_0+2^d.
\]
The first cube contributes zero to \(h_2\). At a later cube, all new vertices are in the face \(R'\) opposite \(R\). Let \(S\subset V(R')\) be that set, let \(\partial S\) be its edge boundary in the graph of \(R'\cong Q_{d-1}\), and let \(E_0\) be the number of new edges with two previously present endpoints. Each edge incident to \(S\) is new, and their number is \(d|S|-e_{R'}(S)\). Therefore the exact change in the linear expression for \(h_2\) is
\[
2\big(d|S|-e_{R'}(S)+E_0\big)-(d+1)|S|
=|\partial S|+2E_0.
\tag{2}
\]
This proves nonnegativity and the claimed formula for any traversal.

In the equality case every step has \(E_0=0\) and \(S=\varnothing\) or all of \(V(R')\), since the opposite-face graph is connected, also when \(d=1\). In the second case the step meets the old complex only along the ridge and has the usual clean attachment. In the first case its whole graph is already present. A graph built by clean cube attachments has no subgraph isomorphic to \(Q_d\) other than the graphs of its attached cubes: induct on the number of layers. If the subgraph uses a vertex in the most recently attached opposite layer, that vertex has degree exactly \(d\) in the ambient graph. The subgraph must contain all its neighbors, so it contains the whole opposite layer by connectedness and then the whole attaching ridge by the matching edges. It uses exactly these \(2^d\) vertices, and the required edges are those of this cube (all edges within the earlier ridge already come from its cube graph under the common-face condition). If the subgraph misses this layer, apply induction. Thus at the first purported all-old equality step its cube graph already comes from an earlier facet; two distinct facets cannot have all the same vertices under the common-face condition. There is no such step. This proves the necessity of the clean ridge construction, and its sufficiency is immediate from (2). In an abstract CW model allowing two distinct cubes with identical boundary, the increment identity remains valid but that equality classification is not asserted.