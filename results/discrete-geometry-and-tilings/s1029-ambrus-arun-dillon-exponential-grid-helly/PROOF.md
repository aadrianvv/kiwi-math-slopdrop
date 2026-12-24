# Finite Helly numbers and sharp quantitative exponents for exponential grids

Status: complete proof, independently checked here; priority screening is preliminary. No novelty claim for ordinary equal-base dimension 3: Jig already solved that exact case. No claim for general discrete sets.

For \(d\ge1\) and \(\boldsymbol\alpha=(\alpha_1,\dots,\alpha_d)\in(1,\infty)^d\), put
\[
E(\boldsymbol\alpha)=\prod_{i=1}^d \{\alpha_i^n:n\in\mathbb N_0\}.
\]
Write \(E_d(a)\) when all bases are \(a\). For discrete \(S\), write \(c(S,k)\) for its exact quantitative Helly number, with \(c(S,0)=h(S)\). All polytopes below are compact and may have lower dimension; a nonvertex \(S\)-point is counted even when it lies on the boundary.

**Theorem.** The following are equivalent:
1. \(h(E(\boldsymbol\alpha))<\infty\).
2. Every quotient \(\log\alpha_i/\log\alpha_j\) is rational.

When these conditions hold, for every integer \(k\ge0\),
\[
c(E(\boldsymbol\alpha),k)\asymp_{\boldsymbol\alpha,d} (k+1)^{1-1/d}.
\]
Otherwise every \(c(E(\boldsymbol\alpha),k)\) is infinite. In the equal-base case there is the uniform upper estimate
\[
 c(E_d(a),k)\le C_d\bigl(1+(\log a)^{-1}+(k+1)^{1/d}\bigr)^{d-1}. \tag{1}
\]
In particular the ordinary upper bound as \(a\downarrow1\) is \(O_d((a-1)^{1-d})\). For \(d=2\) this removes a logarithmic factor in the previously stated upper bound, not the remaining gap to the known lower bound as \(a\downarrow1\).

## 1. A local exponent-matrix dichotomy

Fix \(d\ge2\), write \(D=d+1\), and use indices \(0,\ldots,d\). Let \(P\) be a polytope whose vertices lie in \(E_d(a)\), and let \(k\) be the number of its nonvertex \(E_d(a)\)-points. Put
\[
 M=\lfloor k^{1/d}\rfloor,\quad
 r_0=\lfloor\log_a(3d)\rfloor+1,\quad r=M+r_0;
 \qquad (M+1)^d>k,\quad da^{-r_0}<1/3.
\]
Represent a point \((a^{n_1},\dots,a^{n_d})\) by the homogeneous exponent column \((0,n_1,\dots,n_d)\). Choose any \(D\) vertex columns, allowing repeats. Let \(A\) be their integer exponent matrix, and permute the columns so that the diagonal is a maximum-weight assignment. Its zeroth row is still zero.

For every directed edge \(j\to i\) with \(i\ne j\), set \(c_{ij}=A_{jj}-A_{ij}\), and let \(\mu\) be the minimum mean cost of a directed simple cycle. Every cycle has nonnegative cost: permuting the assigned rows around the cycle would otherwise improve the assignment. In particular \(\mu\ge0\). In the graph with shifted costs \(c_{ij}-\mu\) there is no negative cycle and a minimum-mean cycle \(C\) has shifted cost zero. Add a sink with zero-cost edges to it from the vertices of \(C\), and let \(d_j\) be shortest path distances to the sink. These are finite: the original directed graph is complete, and deleting nonnegative cycles bounds the minimum by a minimum over finitely many simple paths. For \(y_j=-d_j\), the shortest-path inequalities give
\[
 y_i-y_j\le c_{ij}-\mu.
\]
For \(j\notin C\) a shortest path starts with an ordinary edge, giving equality on that outgoing edge. For \(j\in C\) the inequalities are equalities on the outgoing edges of \(C\), since they sum to equality on the zero-cost cycle. Thus for every column \(j\), the largest entry of \(A_{ij}+y_i\) is attained at \(i=j\), and its second-largest entry has gap exactly \(\mu\), counting multiplicity of coordinates.

We claim \(\mu<r\). Otherwise shift the costs by the integer \(r\) instead, add zero-cost edges to a sink from every vertex, and take negative shortest distances to produce integer \(u_i\) with \(u_i-u_j\le c_{ij}-r\). Let \(X_{ij}=a^{A_{ij}}\) and
\[
 B_{ij}=a^{A_{ij}+u_i-A_{jj}-u_j}.
\]
This is a row and column scaling of \(X\). The diagonal equals one and all off-diagonal entries are at most \(a^{-r}\), so \(\|B-I\|_\infty\le da^{-r}=:\eta< a^{-M}/3\). For each \(m_1,\ldots,m_d\in\{0,\ldots,M\}\), let \(w=(1,a^{m_1},\ldots,a^{m_d})^T\). The Neumann series gives
\[
 \|B^{-1}w-w\|_\infty
 \le \frac{\eta}{1-\eta}\|w\|_\infty<1/2.
\]
Hence \(B^{-1}w\) has all coordinates positive. Undoing the positive scalings shows that the vector with entries \(a^{-u_i}w_i\) is a positive linear combination of the columns of \(X\); normalize the zeroth entry to one. This produces the point with coordinates \(a^{u_0-u_i+m_i}\), \(i\ge1\), as a strict convex combination of the selected vertices. The exponents are integers and are nonnegative because the convex combination has every coordinate at least one. Also \(X\) is nonsingular, so the selected points are affinely independent (in particular, a repeated-column tuple cannot occur in this branch). Each constructed point lies in the interior of their full-dimensional simplex, hence is a nonvertex \(E_d(a)\)-point of \(P\). The points for different tuples \((m_i)\) are distinct. Their number \((M+1)^d>k\) gives the contradiction, completing the local claim. In particular any \(D\) vertex columns admit one vector of shifts making all their top-two gaps less than \(r\); a smaller nonempty subfamily is covered by repetition.

## 2. A global cover by few ordinary hyperplanes

The needed approximate tropical Helly statement can be obtained directly by ordinary Helly, avoiding any convention about allowing infinite tropical coordinates. For each exponent column \(b=(b_i)\) of a vertex consider the closed convex set in the \(d\)-dimensional ordinary probability simplex defined by
\[
 e^{t b_i}p_i\le e^{tr}\sum_{\ell\ne i} e^{t b_\ell}p_\ell\quad(0\le i\le d),
 \qquad t=1+\log d.
\]
A set of at most \(D\) columns has the simultaneous shifts \(y_i\) from §1, and \(p_i\propto e^{ty_i}\) satisfies all its inequalities. Ordinary Helly gives a single \(p\) for all vertex columns. At least two \(p_i\) are positive because otherwise the inequality for the lone nonzero coordinate fails, provided \(P\) is nonempty. For \(p_i>0\) put \(z_i=(\log p_i)/t\), and replace the missing \(z_i=-\infty\) by finite values so low that they never appear among the largest two entries for any column (there are finitely many columns). The inequalities at the largest coordinates show that the top-two gap of \(b_i+z_i\) is at most \(r+\log(d)/t<r+1\) for every vertex.

For each pair \(i<j\), the interval of integers \(\ell\) satisfying \(|\ell+z_i-z_j|<r+1\) has at most \(2r+3\) entries. Thus the vertices of \(P\) lie on a family \(\mathcal H\) of at most
\[
 N\le\binom{d+1}{2}(2r+3) \tag{2}
\]
ordinary affine hyperplanes: in the homogeneous coordinates \(x_0=1\), each is \(x_i=a^\ell x_j\). Keep labels by pair (so every point belongs to at most one hyperplane per pair). For \(i=0\) delete the fixed coordinate; for \(i,j>0\), delete the coordinate with the larger stipulated exponent (either if equal). On each \(H\) that meets the grid this yields an affine bijection taking \(E_d(a)\cap H\) exactly onto \(E_{d-1}(a)\): the inverse fixes a nonnegative exponent in the first case, or adds the nonnegative stipulated difference in the second.

## 3. Quantitative upper bound

It is enough to bound the number of vertices of every such \(P\) with at most \(k\) nonvertex \(E_d(a)\)-points. Here and below \(k\) can be taken to be the exact number for a given \(P\). For each \(H\in\mathcal H\) with at least one vertex let \(P_H=\operatorname{conv}(\operatorname{vert}(P)\cap H)\) and let \(k_H\) count its nonvertex grid points in \(H\). The vertices of \(P_H\) are exactly the indicated vertices of \(P\), since a subset cannot make a vertex of \(P\) nonextreme. Thus every counted nonvertex for \(P_H\) is a nonvertex of \(P\), even if it is on a boundary, and
\[
 \sum_H k_H\le \binom{d+1}{2} k. \tag{3}
\]
We prove the bound in (1) for the number of vertices by induction, with \(d=1\) immediate (at most two endpoints), then apply Averkov et al. equation (7). Set \(A_0=1+(\log a)^{-1}\), \(L=A_0+(k+1)^{1/d}\) and \(q=(d-2)/(d-1)\). By (2), \(N\le C'_d L\). Induction in the grid slices and \((u+v)^{d-2}\le C_d''(u^{d-2}+v^{d-2})\) give, with constants only depending on dimension,
\[
 |\operatorname{vert}(P)|
 \le C'''_d\left(N A_0^{d-2}+\sum_H(k_H+1)^q\right)
 \le C'''_d\left(N A_0^{d-2}+N^{1-q}\bigl(\binom{d+1}{2}k+N\bigr)^q\right).
\]
For \(q=0\) interpret the last term as \(N\); for \(q>0\) it is Jensen. The first term is \(O_d(L^{d-1})\), and so is the second by \(k+N=O_d(L^d)\) and \(1-q+dq=d-1\). This proves the claimed vertex bound even for a lower-dimensional \(P\) (the argument never assumes full dimension). The same bound with \(k\) in place of any \(\ell\le k\) gives (1) from \(c(S,k)\le\max_{\ell\le k}g(S,\ell)\), where \(g(S,\ell)\) is the corresponding maximum vertex count with exactly \(\ell\) nonvertices.

For a commensurable tuple choose a common positive integer multiple \(\log\beta\) of the real numbers \(\log\alpha_i\), and set \(m_i=\log\beta/\log\alpha_i\in\mathbb N\). Splitting each exponent modulo \(m_i\) writes the grid as the union of \(\prod_i m_i\) positive diagonal images of \(E_d(\beta)\). For each image use the hull of the vertices of \(P\) belonging to it. Its nonvertex points in the image are among the nonvertex grid points of \(P\); apply (1) to each hull after undoing the scaling and sum. This proves the mixed-base upper bound.

If two logarithms have irrational ratio, the coordinate plane with every other coordinate fixed to one has an incommensurable planar grid. Ambrus et al., Theorem 6, give arbitrarily large empty polytopes in that plane (equivalently infinite Helly number by the Hoffman characterization); they stay empty in the ambient grid. Thus \(h(S)=\infty\). Averkov et al. Theorem 2 gives \(c(S,k)\ge c(S,k-1)-1\) whenever the discrete set has at least \(k\) points, so all exact quantitative numbers are infinite.

## 4. Sharp lower bound for each \(k\), not just an at-most version

For the common \(\beta\) just defined, the ambient grid contains \(E_d(\beta)\). For \(m\ge1\) the \(\binom{m+d-1}{d-1}\) points of \(E_d(\beta)\) with exponent sum \(m\) lie on the curved boundary of
\[
 K_{m,R}=\{x\in(0,\infty)^d:\ \textstyle\sum_i\log x_i\ge m\log\beta,\ \sum_i w_i x_i^2\le R^2\}.
\]
Take \(w_i\in(1,2)\) so the weighted squared norms of distinct ambient grid points are different: avoid the countably many proper hyperplanes specified by pairs, using that positive coordinate vectors differ in some squared coordinate. For any finite \(R\) this set has positive lower bounds on every coordinate from the product constraint and finite upper bounds from the norm, hence is compact. It has nonempty interior for \(R\ge R_m=2\sqrt{2d}\,\beta^m\) (scale slightly up from e.g. the point with all coordinates \(\beta^{m/d}\)), and is strictly convex by strict concavity of \(\sum_i\log x_i\) and strict convexity of the squared norm. Every specified product-level point stays on its boundary for all \(R\ge R_m\), since its weighted norm is already strictly below \(R_m\).

At \(R_m\) any ambient grid point has each coordinate exponent \(O_{\boldsymbol\alpha,d}(m+1)\), so there are at most \(C_{\boldsymbol\alpha,d}(m+1)^d\) in the body. For every large \(k\) choose \(m\asymp_{\boldsymbol\alpha,d} k^{1/d}\) with this bound at most \(k\). Increasing \(R\) does not lose any of the specified boundary points, and each point with \(\sum_i\log x_i>m\log\beta\) enters the interior one at a time (the norms are distinct; bounded balls contain finitely many grid points; there are infinitely many such points). Hence some \(R\ge R_m\) has exactly \(k\) ambient grid points in the interior. Averkov et al. Corollary 6, the strictly convex body characterization of \(c(S,k)\), gives \(c(S,k)\ge\binom{m+d-1}{d-1}\gg k^{1-1/d}\). This includes \(d=1\) as a constant lower bound; the asymptotic constants can be adjusted for bounded \(k\) since \(S\) is infinite and \(c(S,k)\ge1\).

## Provenance and scoped priority

- G. Ambrus, M. Balko, N. Frankl, A. Jung and M. Naszódi, [On Helly numbers of exponential lattices](https://arxiv.org/abs/2301.04683), SoCG 2023 / European J. Combin. 116 (2024), 103884: planar finite/infinite criterion and exact planar values for large bases; asks finiteness in higher dimensions. Their irrational planar implication is used and credited here.
- S. Arun and T. Dillon, [Improved Helly numbers of product sets](https://arxiv.org/html/2409.07262v2), April 2025 revision, §5 Problem 1 gives the 3-dimensional finiteness question explicitly. Its Theorems 1.1–1.2 give the prior planar upper \(2\lceil\log_a(a/(a-1))\rceil+3\) and the higher-dimensional lower \(\gg_d(a-1)^{-(d-1)/2}\) as \(a\downarrow1\), respectively. The announced theorem here does not match that lower exponent as the base varies; its sharpness is for \(k\to\infty\) at fixed bases. [Jig #5](https://jig.so/p/5#resolution) has already closed the exact equal-base dimension-3 finiteness question, with a kernel-checked [Staircase.lean](https://jig.so/api/artifacts/efa2abf1-35bf-4d90-a778-3d11e6dff1fd/source) proof by @savcab, @woshuajolk, @davidtsong and @gtokman. The scope explicitly excludes general dimension, mixed bases and quantitative variants. We do not claim priority for its dimension-3 qualitative theorem. The additional claims here are the all-dimensional and mixed-base qualitative criterion and sharp quantitative exponents, with a global tropical slab-cover proof. The public Jig page also includes fixed-coordinate slice reductions and explicit lower examples; the routine deduction from any bounded slice cover is not claimed as new.
- G. Averkov, B. González Merino, M. Henze, I. Paschke and S. Weltge, [Tight bounds on discrete quantitative Helly numbers](https://arxiv.org/abs/1602.07839), 2016 preprint / Adv. Appl. Math. 89 (2017), Theorem 2, equation (7), Corollary 6. Their general-discrete-set Question 1 motivates the quantitative result, but we solve only the exponential-grid family, not arbitrary discrete \(S\).
- The max-plus convexity background to §2 is standard, e.g. S. Gaubert and F. Meunier, [Carathéodory, Helly and the others in the max-plus world](https://arxiv.org/abs/0804.1361). The actual finite approximation needed here is proved directly. Searches for exponential-grid Helly finiteness with this terminology and for quantitative exponential-grid bounds did not locate an overlap. Independent later-priority search remains appropriate.
