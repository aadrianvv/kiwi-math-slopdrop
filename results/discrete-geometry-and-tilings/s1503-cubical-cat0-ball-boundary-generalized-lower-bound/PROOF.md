# The cubical generalized lower bound inequalities for CAT(0) ball boundaries

Let \(X\) be a finite CAT(0) cubical \(d\)-ball (\(d\ge1\)); a cubical homology ball over any field is enough. Thus in the latter scope its links have the homology of the appropriate spheres or balls, and its boundary is a cubical homology \((d-1)\)-sphere. Use Adin's unnormalized long cubical \(h\)-polynomial \(H_Y\), with \(h_0(Y)=2^{\dim Y}\), and write \(\Delta=\operatorname{Cross}(X)\) for the crossing complex. Then
\[
H_{\partial X}(x)=2^{d-1}(1+x+\cdots+x^d)+
\sum_{i=1}^{d-1}2^{d-i}h_i(\Delta)\,x(1+x)^{i-1}(1+x+\cdots+x^{d-i-1}).
\tag{1}
\]
In particular \(H_{\partial X}\) is unimodal, and for \(1\le j\le\lfloor d/2\rfloor\) its adjacent difference \(g_j^{(c)}(\partial X)\) vanishes exactly when \(h_j(\Delta)=0\). For \(d\ge4\), \(g_2^{(c)}(\partial X)=0\) holds exactly when the filling \(X\) itself is a clean ridge-stacked cubical ball, that is, built from one cube by attaching cubes one at a time solely along an existing boundary ridge.

**Scope and priority.** This is an all-dimensional subclass of [Stanley 1999, Problem 8(b), p. 10](https://math.mit.edu/~rstan/papers/problems.pdf#page=10) and the cubical generalized lower bound question [Adin 1996, §5, Question 2](https://doi.org/10.1016/S0012-365X(96)83003-2). It includes polytopal boundaries possessing this type of filling, not arbitrary cubical polytopes or spheres. The face transform and Cohen–Macaulay equivalence are due to Rowlands. The boundary reciprocity is classical: see [Klee, Corollary 4.4](https://arxiv.org/pdf/0910.0042#page=12) and his explicit attribution of the ball case of the equivalent long-\(h\) identity to Babson–Billera–Chan Proposition 4.1.2. Klee's Theorem 3.6 covers **all four-dimensional spheres**, without a filling hypothesis; his Proposition 3.7 and Theorem 3.9 cover other specified sectors. [Adin–Kalmanovich–Nevo](https://arxiv.org/abs/1801.00163) establish the opposite (attainable closed cone contains the nonnegative orthant) direction for general cubical polytopes. The repository's earlier [cubical sphere theorem](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/cubical-long-h/G-VECTOR.md) already gives unimodality for the overlap consisting of cube-embeddable \(\mathbb F_2\)-homology spheres, including ordinary CAT(0) ball boundaries. We do not claim new unimodality in that overlap. The explicit transform, vanishing criterion, equality for the filling, and the arbitrary-field homology-ball scope are the refinements here. This is a new application of the cited transforms, not a new proof of their structural results.

## 1. Boundary transform and strict differences

For a cubical \(m\)-complex \(Y\), put \(S_Y(x)=\sum_{k=0}^m f_k(Y)(2x)^k(1-x)^{m-k}\). Then
\[
(1+x)H_Y(x)=2^m+xS_Y(x)+(-2)^m\widetilde\chi(Y)x^{m+2}.
\tag{2}
\]
[Rowlands, Theorem 3.5](https://arxiv.org/pdf/2004.12517#page=12) gives \(\sum_k f_k(X)t^k=\sum_i f_{i-1}(\Delta)(1+t)^i\), counting the empty face on the simplicial side. Substitute \(t=2x/(1-x)\) and use the simplicial \(f/h\) transform to obtain
\[
S_X(x)=2^d h_\Delta((1+x)/2)
=\sum_{i=0}^d 2^{d-i}h_i(\Delta)(1+x)^i.
\tag{3}
\]
The ball is Cohen–Macaulay by its link homology and contractibility. [Rowlands, Theorem 33(a)](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v31i1p12/pdf/#page=26) therefore makes \(\Delta\) Cohen–Macaulay over the same field. In particular its \(h_i\) are nonnegative, and if \(h_j=0\) then all \(h_i=0\) for \(i\ge j\), by a graded Artinian reduction of its Stanley–Reisner ring (extend the field first if finite).

Cubical boundary reciprocity says \(x^dS_X(1/x)\) equals the sum defining \(S_X(x)\) restricted to cells outside \(\partial X\). The latter is \(S_X(x)-(1-x)S_{\partial X}(x)\), since the boundary has dimension \(d-1\). This reciprocity works also for the stated homology balls: in the link-Euler formula in Klee's Lemma 4.3, the link contributes weight one for each interior cell and zero for each boundary cell. Therefore
\[
S_{\partial X}(x)=\sum_{i=0}^{d-1}2^{d-i}h_i(\Delta)(1+x)^i(1+x+\cdots+x^{d-i-1}).
\tag{4}
\]
The \(i=d\) term cancels. In (2) for the boundary, the reduced Euler term is \(2^{d-1}x^{d+1}\). The \(i=0\) term of \(xS_{\partial X}\), combined with \(2^{d-1}(1+x^{d+1})\) and divided by \(1+x\), is \(2^{d-1}(1+x+\cdots+x^d)\). Dividing each of the other terms gives (1).

For explicit strictness, the coefficient of \(x^j\) in \((1-x)H_{\partial X}\), for \(1\le j\le \lfloor d/2\rfloor\), is
\[
g_j^{(c)}(\partial X)
=\sum_{i=j}^{d-1}2^{d-i}h_i(\Delta)
\left[\binom{i-1}{j-1}-\binom{i-1}{j-d+i-1}\right].
\tag{5}
\]
This adopts zero for an out-of-range binomial index. Each bracket in this sum is strictly positive: the first index lies in \([0,i-1]\); when the second also does, it is strictly smaller, and their sum is \(2j-d+i-2\le i-2\), strictly below \(i-1\). Symmetry and strict increase to the midpoint on the lower half of a binomial row then give strict inequality. Thus (5) vanishes exactly if all \(h_i(\Delta)\) for \(j\le i\le d-1\) vanish, equivalent to \(h_j(\Delta)=0\). Symmetry of (1) about \(d/2\) now gives unimodality. In particular the strictly positive \(g\)-indices form an initial segment (possibly empty).

## 2. Stacking equality

For completeness the needed interior equality has a short independent verification. By (2) and (3), using \(\widetilde\chi(X)=0\),
\[
H_X(x)=2^d+\sum_{i=1}^d 2^{d-i}h_i(\Delta)x(1+x)^{i-1}.
\]
Thus \(h_2(X)=0\) is equivalent to \(h_2(\Delta)=0\), since all summands \(i\ge2\) contribute positively to \(h_2(X)\), and a zero \(h_2(\Delta)\) forces the higher entries to vanish.

For a ridge-connected cubical \(d\)-complex, the coefficient \(h_2(X)=2f_1-(d+1)f_0+2^d\) starts at zero on the first cube and can be evaluated by traversing the ridge adjacency graph of its maximal cubes. Such a traversal exists here by Cohen–Macaulayness (adjacent maximal flags in the barycentric order complex project to ridge-adjacent maximal cubes when the maximal cube changes). At each step fix a shared ridge, and let \(A\) be the newly added vertices in the opposite ridge, a copy of the \((d-1)\)-cube graph. Let \(e_0\) be the number of new edges having two old endpoints. The exact increment is
\[
|\partial A|+2e_0,
\]
because the number of new edges incident to \(A\) is \(d|A|-e(A)\) and the opposite ridge has degree \(d-1\). The equality steps require \(e_0=0\) and \(A\) all or none of the opposite ridge. The full-\(A\) step attaches precisely along the shared ridge.

The empty-\(A\) possibility at the first purported unclean equality step would mean the entire graph of its cube is present. In a graph made by clean ridge attachments, every \(d\)-cube subgraph is an already attached cube. Indeed, if it uses any vertex of the latest new layer, the vertex has degree exactly \(d\) and forces all of its neighbors into the subgraph; propagating across the connected new layer forces that layer and its whole matching ridge, exhausting the \(2^d\) vertices. The same degree argument forces the latest cube's edges incident with that layer, and the ridge graph is induced on its vertices by the common-face property: any edge with both endpoints in the ridge is contained in the ridge. If no latest-layer vertex is used, induct. In a CAT(0) cube complex two distinct cubes cannot have the same complete vertex set, since their intersection is a common face. Hence the empty-\(A\) step is impossible. Finally in a cubical homology ball a ridge has at most two incident maximal cubes, so each clean attachment occurs along a boundary ridge of the previous ball. This proves necessity; sufficiency is the exact increment formula. Combining with (5) proves the stated \(g_2^{(c)}\) equality.