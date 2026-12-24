# One dimension less for ellipsoid hull representations

A convex geometry of convex dimension \(q\ge2\) can be realized, with its entire hull closure, by nondegenerate ellipsoids in \(\mathbb R^{q-1}\), arbitrarily close to a common unit ball and all containing it. In particular every finite convex geometry of convex dimension at most three has a planar ellipse realization. This gives the positive half of the **convex dimension** threshold asked for in [Adaricheva et al., Question 1](https://link.springer.com/article/10.1007/s44146-024-00112-2). Using the separate recent Goel preprint as an input for the negative half, the threshold is four: it is the smallest convex dimension of a nonrealizable geometry in the plane. The separate smallest-*cardinality* question is not answered here.

Kincses's [ellipsoid representation theorem](https://arxiv.org/abs/1701.03333), also quoted as [Adaricheva–Agarwal–Nevo, Theorem 4.1](https://arxiv.org/pdf/2308.07384#page=9), realizes convex dimension \(q\) in \(\mathbb R^q\). The direct construction saves one dimension by allowing translations; the (q=2) interval case is already [Czédli, Corollary 4.6](https://www.math.u-szeged.hu/~czedli/m/publ.pdf/czedli_finite-convex-geometries-of-circles.pdf#page=21). It concerns containment in the convex hull of **any subfamily**, not only singleton containment. [Goel, Theorem 1.1 and Proposition 1.2](https://hexagonmath.org/pdf/2612.00626v1#page=4), first dated 6 December 2026, already determines the order-dimension threshold for planar ellipse **posets**. We use and credit its negative theorem without re-proving it here; neither its poset obstruction nor its positive result for three-order posets (even with collinear major axes) is claimed here.

## 1. Quadratic slots and a uniform sign margin

Choose \(q\) affinely independent unit vectors \(u_1,\ldots,u_q\in\mathbb R^{q-1}\), for example the vertices of a regular simplex on its unit circumsphere. Let \(\ell_i\) be their affine barycentric coordinate functions, so \(\sum_i\ell_i=1\) and \(\ell_i(u_j)=\mathbf1_{\{i=j\}}\). On the unit sphere define \(g_i(u)=\ell_i(u)^2\). These functions are nonnegative, isolate the \(q\) test directions, and their sum is at least \(1/q\) by Cauchy–Schwarz. In dimension two the slots are trigonometric polynomials of degree at most two.

Represent the convex geometry by \(q\) total orders on \(X\) via the Edelman–Jamison characterization: for nonempty \(S\subseteq X\), \(x\) belongs to its closure if and only if \(r_i(x)\le\max_{s\in S}r_i(s)\) for every \(i\), where \(r_i\) is the rank in order \(i\). Use ranks \(0,\ldots,|X|-1\), choose \(B>q\), and set
\[
F_x(u)=\sum_{i=1}^{q}B^{r_i(x)}g_i(u).
\]
For \(x\notin S\) that is in the closure, for each \(i\) some \(s_i\in S\) has \(r_i(s_i)\ge r_i(x)+1\). Given \(u\), choose \(i\) with largest summand in \(F_x(u)\). Then
\[
\max_{s\in S}F_s(u)\ge B^{r_i(s_i)}g_i(u)
\ge (B/q)F_x(u).
\]
Here \(F_x(u)\ge 1/q\), so this is a uniform positive additive margin. Conversely, if \(x\) is outside the closure, for some \(j\) every \(s\in S\) has \(r_j(s)<r_j(x)\). At the test direction \(u_j\) all other slots vanish, and \(F_x(u_j)>\max_{s\in S}F_s(u_j)\) with a positive gap (bounded below uniformly over the finite rank list). Thus all required hull relations have strict uniform margins, or strict witness directions, before perturbation.

## 2. Integrating the slots into true ellipsoid support functions

On the unit sphere each \(F_x\) has the form \(b_x\cdot u+u^\top A_xu\), with \(A_x\) real symmetric: absorb its constant term as a multiple of \(u^\top Iu\). For small positive \(\epsilon\), take
\[
E_x=\epsilon b_x+(I+2\epsilon A_x)^{1/2}\mathbb B^{q-1}.
\]
All matrices are positive definite for sufficiently small \(\epsilon\). Exactly
\[
h_{E_x}(u)=\epsilon b_x\cdot u+\sqrt{1+2\epsilon u^\top A_xu}
=1+\epsilon F_x(u)+O(\epsilon^2),
\]
uniformly over \(x\) and unit \(u\) by finiteness. Since the inequalities of §1 have a uniform strict margin before the common scaling, the \(O(\epsilon^2)\) remainders preserve all required comparisons simultaneously. The exact support identity \(h_{\operatorname{conv}(\bigcup_{s\in S}E_s)}=\max_{s\in S}h_{E_s}\) now proves the hull representation (empty and already-present elements are automatic). The ellipsoids are distinct, since a test-direction contrast from any one generating total order separates every two ranks. The positive lower bound on \(F_x\) gives \(\mathbb B^{q-1}\subset\operatorname{int}(E_x)\) for sufficiently small \(\epsilon\), and uniform convergence of the support functions gives \(E_x\subset(1+\delta)\mathbb B^{q-1}\) for any prescribed \(\delta>0\). Dimension one convex geometries can use a nested chain of disks in the plane. Taking the boundaries of the ellipsoids instead of the solid bodies does not change any closure test.

## 3. Planar threshold using the separate Goel preprint

Let \(P\) be a finite order-dimension-four poset with no planar ellipse containment representation, given by [Goel, Theorem 1.1(1)](https://hexagonmath.org/pdf/2612.00626v1#page=4). If desired even to exclude degenerate line segments and points, take the ordinal sum \(S_3\oplus P\), with the standard three-dimensional example below \(P\). This still has a four-order realizer by concatenating orders. In any containment representation, a degenerate ellipse representing an upper element would put all the \(S_3\) ellipses on one line, where interval containment orders have order dimension at most two, a contradiction. Thus all upper ellipses would be nondegenerate.

Generate a convex geometry from any four-order realizer of this poset (or of \(P\) alone for nondegenerate ellipses). Its singleton closures have containment order exactly the given poset: \(y\in\operatorname{cl}\{x\}\) iff \(y\le x\) in every order. This bridge is already used by Adaricheva–Agarwal–Nevo for spheres. An ellipse hull realization would therefore give the forbidden ellipse inclusion representation. The geometry has convex dimension exactly four, since it is generated by four orders and the positive theorem excludes any smaller dimension for a counterexample. This proves sharpness of the planar threshold without a claim about smallest ground-set size or about minimum ambient dimension in all higher dimensions.