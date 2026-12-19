# Equality in Bang's affine plank inequality for strictly convex and smooth bodies

**Theorem.** Let \(K\subset\mathbf R^d\) be a full-dimensional convex body. Suppose that \(K\) is strictly convex, or that every boundary point of \(K\) has a unique supporting hyperplane (in particular, \(\partial K\) may be \(C^1\)). If finitely many closed planks cover \(K\) and their widths relative to \(K\) sum to \(1\), all the positive-width planks are parallel. Their closed intervals of projection partition the projected interval of \(K\), with disjoint interiors. Conversely such a parallel cover attains equality. Neither central symmetry nor positive curvature is required.

**Scope and priority.** The underlying inequality is due to the prior [December 2026 Hexagon proof contributed by Balitskiy and Krachun, Theorem 1](https://hexagonmath.org/pdf/2612.01526v1), not to this note. We use its three-letter integration method, keeping the individual nonnegative terms discarded in its argument. Its stated result and its §8 remarks do not classify equality. Equality is a separate older problem: [Hunter, Proc. AMS 117 (1993), 819–821](https://doi.org/10.1090/S0002-9939-1993-1145419-5) studied it for two planar planks and for three planks covering a triangle; [Balitskiy's Winter 2025 project sheet](https://math.uni.lu/eml/2025Winter/proposalWinter25_AlexeyBalitskiy.pdf#page=1) explicitly asks for the three-plank equality classification. [Zaz Brown's expanded October 2026 manuscript, Appendix A, Lemma A.1 and Theorem A.2](https://zazbrown.com/r/quantitative-3planks-2d-expanded.pdf#page=15) gives the classification for at most three planks on arbitrary planar convex bodies, including nonparallel families. Here the number of planks and the dimension are arbitrary, but the stated geometric hypothesis is essential to the proof. In particular this is not a classification for all polygonal or general bodies.

## 1. The equality budget

Remove the zero-width planks: outside their finite union of hyperplanes a dense subset of the interior of \(K\) is still covered, and the union of the positive planks is closed. For each of the remaining planks, its interval lies inside the projected interval of \(K\). Indeed, otherwise trim off the overhang, or discard the plank if it is disjoint. The new family still covers \(K\) and has smaller sum of relative widths, contrary to the prior inequality (which allows zero widths). Write \(n\) for the remaining number, and \(p_i>0\) for the relative widths, with \(\sum_i p_i=1\). Write \(P_i=\{0\le \theta_i\le1\}\) for an affine \(\theta_i\) whose linear part is nonzero. Its letters are \(Y_{i,0}=1,\ Y_{i,-}=-\theta_i,\ Y_{i,+}=\theta_i-1\). In particular \(\max_K Y_{i,s}\ge0\) for both signs \(s\), even if the corresponding plank end touches a support plane.

Use the notation of [Hexagon §§4–6](https://hexagonmath.org/pdf/2612.01526v1#page=4). For a word \(\sigma\in\{-,0,+\}^n\) set
\[
H_\sigma(x)=\max_{z\in K}\sum_i x_iY_{i,\sigma_i}(z),\qquad \rho_\sigma(x)=e^{-H_\sigma(x)} .
\]
Integrate over \([0,T]\) for sign letters and \([0,\infty)\) for zero letters; \(W_\sigma\) is the box integral, \(A_i\) and \(A_{ij}\) its face integrals at \(x_i=0\) and \(x_i=x_j=0\), and \(B_i\) is the face integral at \(x_i=0\) with extra factor \(\partial_i^+H_\sigma\). Put \(M_{ii}=B_i,\ M_{ij}=A_{ij}\) for \(i\ne j\). By Proposition 3,
\[
S_\sigma(v):=\frac{(A\cdot v)^2}{W_\sigma}-v^\top Mv\ge0 .
\tag{1}
\]
For each \(T\), take the array \(g=g_T\) from Lemma 6, with \(D_i g\) the sum along the three entries on its \(i\)-line, \(v(\sigma)=(D_i g(\sigma))_{i=1}^n\) and \(Lg(\sigma)=A\cdot v(\sigma)\). Then \(Lg(0)=1\), \(Lg(\omega)^2=1\) for complete words (all letters nonzero), and \(Lg\) vanishes at other words. With \(d_i=D_i g(0)\), we have \(\sum_i d_i=1\).

Sum the identities defining \(S_\sigma(v(\sigma))\). In the diagonal terms, \(D_i g\) is constant on its line; Proposition 4(b,c) makes each grouped term nonnegative and gives \(d_i^2/p_i\) for the line through zero. In the mixed \(i,j\) terms, \(A_{ij}\) is constant on every nine-cell slice on which the other letters are fixed. The sum of \(D_i g\,D_jg\) on such a slice is \((\sum_{\rm slice}g)^2\); hence these terms are nonnegative too. For a covering, Proposition 2 gives \(W_\omega(T)\to\infty\) for each complete word, so the sum of the leftmost terms in (1) is \(1+\sum_\omega W_\omega(T)^{-1}=1+o(1)\). Also
\(\sum_i d_i^2/p_i=1+\sum_i(d_i-p_i)^2/p_i\).
Consequently,
\[
 d_i\to p_i,\quad S_\sigma(v(\sigma))\to0\ \ \text{for every word},\qquad
 \sum_{s\in\{-,0,+\}}D_i g(j=s)\to0\ \ \text{for }i\ne j .
\tag{2}
\]
In the last expression every unshown letter may be taken to be zero: the coefficient of this particular slice square is \(A_{ij}=1\), since fixing \(x_i=x_j=0\) leaves only exponential integrations from the zero letters. These are individual consequences of a finite sum of nonnegative terms, not an interchange with a limiting array.

## 2. Coercivity for a bent two-letter sector

Consider a word with sign letters at \(i,j\) and all others zero. Let \(U=Y_{i,\sigma_i}, V=Y_{j,\sigma_j}\), \(a=\max_K U\ge0,\ b=\max_K V\ge0\). Select \(z_U\) on the \(U\)-support face maximizing \(V\) there, and \(z_V\) on the \(V\)-support face maximizing \(U\) there. Write \(v_0=V(z_U),u_0=U(z_V)\). Suppose that \(u_0<a,\ v_0<b\) and, for \(x,y>0\) on the crossover ray \((a-u_0)x=(b-v_0)y\),
\[
 H(x,y):=\max_K(xU+yV)>H_0(x,y):=\max\{ax+v_0y,\ u_0x+by\}.
\tag{3}
\]
This is a fixed open sector gap by continuity and homogeneity; always \(H\ge H_0\).

For this word the form (1) depends only on the two corresponding entries \(\eta=(\eta_1,\eta_2)=(D_i g,D_j g)\). Indeed the zero-letter box integration for a moving lower corner contributes a factor \(e^{-\sum a_k}\) in those coordinates, whose logarithm is linear. Equivalently \(A_k=W_\sigma\), \(B_k=W_\sigma\) and \(A_{ik}=A_i\) for zero letters \(k\); thus the corresponding rows of \(AA^\top/W_\sigma-M\) vanish. Let \(G_c(T)=\int_0^T e^{-ct}\,dt\). For the two nonzero letters put
\[
 W=\int_{[0,T]^2}e^{-H},\quad W_0=\int_{[0,T]^2}e^{-H_0},\quad
 A=(G_b,G_a)^\top,\qquad
 M=\begin{pmatrix}u_0 G_b&1\\1&v_0 G_a\end{pmatrix}.
\tag{4}
\]
These same \(A,M\) apply to the \(H_0\) integral. For an axis point \((0,y)\) with \(y>0\), the right derivative in \(x\) of \(H\) is \(\max_{\{V=b\}}U=u_0\): the lower bound is attained by \(z_V\), while any limit point as \(x\downarrow0\) of maximizing points belongs to that face and gives the reverse bound. The other axis is identical. For \(H_0\) use the unique active linear form on each positive axis. Proposition 3 likewise applies to \(H_0\), either by its local proof (log-concavity of the truncated quadrant integral) or by viewing \(H_0\) as the same support construction on the segment \([z_U,z_V]\). Thus
\[
 Q:=AA^\top/W-M = Q_0+(W^{-1}-W_0^{-1})AA^\top,\qquad Q_0:=AA^\top/W_0-M\succeq0.
\tag{5}
\]
We show that \(\eta(T)^\top Q(T)\eta(T)\to0\) implies \(\eta(T)\to0\), even when a maximum in (4) vanishes.

**Both \(a,b>0\).** At the limit one can rescale \(x\mapsto ax,y\mapsto by\) and write \(a=b=1\): the limiting \(Q\) in original coordinates is congruent via \(\operatorname{diag}(\sqrt{a/b},\sqrt{b/a})\) to the normalized form, with \(u_0,v_0\) replaced by \(u_0/a,v_0/b\). The rectangular cutoffs both exhaust the quadrant. Write \(u,v<1\) for these normalized values. If \(uv<1\), \(H_0\) is positive off zero in the quadrant. The polygon \(H_0\le1\) there has vertices \(0,(1,0),((1-v)/(1-uv),(1-u)/(1-uv)),(0,1)\). Twice its area is the quadrant integral of \(e^{-H_0}\) by homogeneity, so (3) gives
\[
 W_\infty<(2-u-v)/(1-uv).
\]
Since \(A_\infty=(1,1)^\top\), the determinant of \(A_\infty A_\infty^\top-W_\infty M_\infty\) is \(W_\infty[2-u-v-W_\infty(1-uv)]>0\). Its diagonal \(1-u W_\infty\) is positive: this is immediate if \(u\le0\), while if \(u>0\), \(H\ge ux+y\), with strict inequality on an open sector near the positive \(x\)-axis, so \(W_\infty<1/u\). Interchanging coordinates gives the same conclusion for \(v\). The limiting \(Q\) is positive definite.

If \(uv>1\), both \(u,v<0\), and \(-M_\infty\) is already positive definite, giving a uniform lower bound for \(Q(T)\). If \(uv=1\), both \(u,v<0\), and \(H_0>0\) off zero except on the crossover ray; there \(H>0\) by (3). Compactness of the angular quadrant gives \(W_\infty<\infty\). Now \(-M_\infty\) is positive semidefinite of rank one with null direction having two strictly positive entries, so addition of \(A_\infty A_\infty^\top/W_\infty\) again gives a positive definite limit. In every subcase, \(Q(T)\) is uniformly coercive for large \(T\).

**Both \(a=b=0\).** Now \(u_0,v_0<0\), so \(-M\) is uniformly positive definite for large \(T\), since its two positive diagonal entries grow linearly and the off-diagonal entries are fixed.

**Exactly one zero.** By symmetry let \(a=0<b\), with \(u_0<0\). Then \(A=(G_b,T)^\top\) and \(G_b\to1/b\). If \(v_0<0\), \(-M\) is uniformly positive definite for large \(T\): its first diagonal is bounded away from zero and its second grows linearly. For \(v_0>0\), \(H_0\ge v_0y\), and \(W_0\asymp T\) by also restricting \(y\) to a fixed bounded interval and \(x\) to a long interval where \(H_0=v_0y\). A fixed bounded packet in the open gap of (3) gives \(W_0-W\ge c>0\). For \(v_0=0\), \(H_0=\max(0,u_0x+by)\) is zero on a wedge of positive area fraction, so \(W_0\asymp T^2\). The crossover ray is the upper edge of that wedge and \(H>0\) there. A closed angular subcone just inside the wedge has \(H\ge c\|(x,y)\|\), giving \(W_0-W\ge c'T^2\) by taking radii comparable to \(T\) in that subcone inside the square. In both cases \(v_0\ge0\),
\[
 W^{-1}-W_0^{-1}\ \ge\ (W_0-W)/W_0^2\ \ge\ c/T^2.
\]
By (5), vanishing slack forces \(\eta_2+(G_b/T)\eta_1=o(1)\). Furthermore \(Q_{0,11}\ge-u_0G_b\ge c>0\), \(|Q_{0,12}|=|G_bT/W_0-1|\le C\), and \(Q_{0,22}\ge0\). Thus \(0\le\eta^\top Q_0\eta\le\eta^\top Q\eta\), but \(\eta^\top Q_0\eta\ge c\eta_1^2-C'|\eta_1\eta_2|\ge(c-o(1))\eta_1^2-o(1)|\eta_1|\). It follows first that \(\eta_1\to0\), then that \(\eta_2\to0\). This handles genuine support-plane contacts without assuming differentiability of the boundary.

## 3. Excluding nonparallel directions

Suppose \(i,j\) have nonparallel normals. Fix one of the two signs at \(j\). If \(K\) is strictly convex, each of the signed support faces in question is a singleton. The opposite support points for \(i\) are different, so choose an \(i\)-sign whose support point is different from the chosen \(j\)-support point. Then the strict axis inequalities in §2 hold, and on the positive crossover ray equality in (3) would make both distinct points maximize the same affine function with nonzero linear part. That contradicts strict convexity. If instead each boundary point has a unique supporting hyperplane, the \(U,V\) support faces are disjoint for either \(i\)-sign since their normals are independent. If (3) failed at the crossover, \(z_U\) would then have both the \(U\) and the \(xU+yV\) supporting hyperplanes, again with independent normals. Hence (3) holds in this case as well.

Applying §2 to (2) forces \(D_i g(j=s)\to0\) for the chosen \(j\)-sign, since an \(i\)-line sum does not depend on the \(i\)-letter used to name it. Repeat for the other \(j\)-sign. The slice limit in (2) now gives \(d_i\to0\), contradicting \(d_i\to p_i>0\). Thus there is no nonparallel pair. The union of the resulting intervals equals the full projected interval after trimming. Since their lengths sum to its length, their interiors cannot overlap. The converse follows by summing lengths.
