# The sharp Hug–Schneider mixed-volume inequality with two arbitrary bodies

## 1. Exact statements and sources

Write B^n for the Euclidean unit ball, κ_n for its volume, and κ_0=1. Mixed volume is normalized by V_n(A,…,A)=vol_n(A); intrinsic volumes are normalized by vol_n(A+rB^n)=Σ_{j=0}^n κ_{n-j}V_j(A)r^{n-j}. In particular V_1 is intrinsic width (a segment's length). Define E_A=span(A−A).

**Theorem A.** For every n≥2 and all nonempty compact convex sets K,L⊂R^n,
\[
 V_n(K,L,B^n[n-2])
 \le \frac{\kappa_{n-2}}{n(n-1)}\,V_1(K)V_1(L).
 \tag{1}
\]
Equality holds precisely when E_K⊥E_L, including the automatic equality when one set is a point. Nontrivial equality occurs in every dimension, for orthogonal nondegenerate segments. In particular full-dimensional sets give strict inequality.

This is exactly the arbitrary-body extension at j=2 of [Hug–Schneider, *Reverse inequalities for zonoids and their application*, Adv. Math. (2011), Theorem 2, Eq. (19) and conjecture immediately after](https://home.mathematik.uni-freiburg.de/rschnei/Rev.Inequ.Adv.Math.submit.pdf#page=9). They already record the planar case of Betke–Weil. [Artstein-Avidan–Florentin–Ostrover (2014), Theorem 1.2, Eq. (3)](https://arxiv.org/pdf/1306.1315#page=2) proves (1) when one of K,L is a zonoid and explicitly asks for arbitrary pairs. Their normalization is equivalent by κ_{n−1}V_1(K)=nV_n(K,B^n[n−1]), and the two-zonoid and planar cases are prior. [Böröczky–Hug, arXiv:2106.13143, Theorem 1.3 and Remark 1.4(c)](https://arxiv.org/pdf/2106.13143#page=3) recovers the one-zonoid bound. The present argument treats arbitrary pairs, not the conjecture for three or more arbitrary entries.

More generally, let Z_1,…,Z_m be zonoids, α_i≥1, s=Σα_i≤n−2 and q=n−s−2. Empty zonoid lists are allowed.

**Theorem B.**
\[
 \frac{n!}{q!\prod_i\alpha_i!}\,
 V_n(K,L,B^n[q],Z_1[\alpha_1],\ldots,Z_m[\alpha_m])
 \le \kappa_q V_1(K)V_1(L)\prod_i V_{\alpha_i}(Z_i).
 \tag{2}
\]
When the right-hand side is positive, equality holds precisely when E_K,E_L,E_{Z_1},…,E_{Z_m} are pairwise orthogonal. The case q=0 is within Böröczky–Hug Theorem 1.5, including their dimension condition (here it follows from orthogonality and the total allotted dimension n). The improvement is the exact κ_q with q≥1, for two arbitrary singleton bodies. For all α_i=1, (2) proves the 2011 Eq. (19) in *every* slot count with at most two arbitrary entries and remaining entries zonoids.

## 2. Mixed volume as Gaussian Sobolev form

Let G be standard Gaussian on R^n, and f,g the homogeneous support functions of K,L. Then
\[
V_1(K)=\sqrt{2\pi}\,\mathbb E f(G),\qquad
 V_n(K,L,B^n[n-2])
 = \frac{\kappa_n}{n-1}
 \big[\mathbb E f(G)g(G)-\mathbb E\langle\nabla f(G),\nabla g(G)\rangle\big].
 \tag{3}
\]
The first is Sudakov's formula. The second is exactly the finite-dimensional polarized second intrinsic volume formula; see [Yusen Long, arXiv:2305.13428, Theorem 1.2 Eq. (1.2), attributing the antecedents to Schneider and Chevet](https://arxiv.org/pdf/2305.13428#page=4), which also establishes it in Hilbert space. Here is a direct finite-dimensional normalization/proof. For smooth spherical supports f_S,g_S, the tangent matrix for B^n is the identity and mixing a matrix with n−2 identities gives its trace divided by n−1. The mixed area integral therefore gives (with U uniform on the sphere)
\[
 V_n(K,L,B^n[n-2])
 =\kappa_n\mathbb E\big[f_S(U)g_S(U)
 -(n-1)^{-1}\langle\nabla_S f_S(U),\nabla_S g_S(U)\rangle\big].
\]
This uses spherical integration by parts of tr(D²_S g_S+g_S I). Now G=RU, R independent of U and E R²=n; by homogeneity ∇f(RU)=f_S(U)U+∇_Sf_S(U). Substitute to get (3). Likewise nV_n(K,B^n[n−1])=nκ_n E f_S(U)=κ_{n−1}V_1(K). The identity for V_1 in (3) follows using E R=√2 Γ((n+1)/2)/Γ(n/2). The spherical calculation includes n=2 with tr on a one-dimensional tangent space and B[0].

For arbitrary supports, convolve them with smooth positive probability approximate identities in SO(n), i.e. average f(R'x) over rotations R' near identity. This preserves convexity and homogeneity and gives smooth sphere restrictions. The area-density calculation can first add δ|x| to each support so the spherical matrices are positive definite, then take δ↓0. Approximation gives locally uniform convergence of the homogeneous functions, a uniform global Lipschitz bound and convergence of their gradients at all nonzero differentiability points of the limiting convex function. This last fact follows by taking subsequential limits in the subgradient inequalities, which force the unique limiting gradient. Mixed volumes are continuous under uniform support convergence. Gaussian dominated convergence applies to all terms of (3). This also covers points and bodies in proper affine subspaces.

## 3. A convex Gaussian two-function interpolation

For independent standard Gaussians G,G′ put G_t=tG+√(1−t²)G′ for 0≤t≤1 and let
\[
F(t)=\mathbb E[f(G)g(G_t)],\qquad
J(t)=\mathbb E[\langle\nabla f(G),\nabla g(G_t)\rangle].
\]
For smooth convex Lipschitz functions obtained by Euclidean mollification, the standard Gaussian covariance derivative identity (Price's formula) gives, for 0≤t<1,
\[
F'(t)=J(t),\qquad F''(t)=\mathbb E\operatorname{tr}(D² f(G)D² g(G_t))\ge0.
\tag{4}
\]
For completeness, the joint density p_t satisfies ∂_t p_t=Σ_i ∂_{x_i}∂_{y_i}p_t, as follows directly by Fourier transform of the Gaussian. Integrate by parts once per variable for F′, and apply the identity again to get F″; mollified functions have linear growth and bounded derivatives of each positive order for fixed smoothing, so the Gaussian bounds justify the operations on compact subintervals of t<1. In (4) matrices at both points are positive semidefinite, whose product trace is nonnegative. This is a use of the classical differentiation formula rather than a claim to a new covariance derivative; see [Voigtlaender, *A General Version of Price's Theorem*, J. Theoret. Probab.](https://doi.org/10.1007/s10959-020-01017-w).

For general convex Lipschitz f,g, Euclidean convolution (not used for the spherical volume formula) preserves convexity and gives uniformly bounded gradients converging a.e. to those of f,g and locally uniformly convergent functions of uniformly linear growth. It follows by dominated convergence that F is convex and
\[
 F(t)-F(0)=\int_0^t J(u)\,du
\]
also at t=1, by applying the identity to the smooth approximants up to t<1, then taking t↑1 with bounded J. The function J is continuous at 1: approximate the bounded gradient components in Gaussian L² by bounded continuous functions, with uniform Cauchy–Schwarz error in t since both marginals are standard; then G_t→G a.s. proves the claim. Thus F'_-(1)=J(1), and
\[
 F(1)-F(0)\le J(1), \qquad F(0)=\mathbb E f(G)\mathbb E g(G).
 \tag{5}
\]
Combining (3) and (5), and using κ_n=(2π/n)κ_{n−2}, gives (1).

**Exact equality.** If equality holds in (5), the convex function F is affine on [0,1]. Its second derivative at zero (from the smooth joint Gaussian density on −1<t<1) is
\[
 F''(0)=\operatorname{tr}(M_fM_g),\quad
 M_f=\mathbb E[f(G)(GG^\top-I)],\quad M_g=\mathbb E[g(G)(GG^\top-I)].
 \tag{6}
\]
Indeed the density's second derivative at zero is the independent product density multiplied by Σ_{i,j}(x_ix_j−δ_{ij})(y_iy_j−δ_{ij}); dominated differentiation near zero holds for the linear-growth supports. For any v, v^TM_fv is the integral of the strictly positive Gaussian density against the nonnegative distributional directional Hessian measure ∂²_v f. Integration by parts can be justified first with smooth compact cutoffs χ(x/R) increasing to one; derivative-cutoff errors vanish by Gaussian decay and linear growth, hence the integral is finite. Thus M_f is PSD, and v^TM_fv=0 exactly when ∂²_v f is identically zero. In that case Euclidean mollification makes f affine along all v-lines and locally uniform convergence gives the same property for f. In particular f(v)+f(−v)=0 at the origin, so K has zero width in direction v, equivalent to v⊥E_K. Conversely, zero width in direction v makes the support affine in v. Hence ker M_f=E_K^⊥, and likewise ker M_g=E_L^⊥. Equality forces (6) to be zero, hence these matrices have orthogonal ranges, namely E_K⊥E_L. If the ranges are orthogonal, translate each body to lie in its direction space. Its support then depends on the corresponding projection; the projections of G and G_t onto orthogonal spaces are independent for every t. Therefore F is constant and equality holds. Translations preserve the two intrinsic/mixed volumes. This proof covers all degenerate cases without nondegeneracy of the supports.

## 4. Segment projection, arbitrary zonoid blocks, and their equality cases

For a translated zonoid use the generating measure representation Z=∫ S(v)dµ_Z(v) in the sense of support functions, with S(v)=[−v/2,v/2] of length one. The normalizing measure in the convention h_Z(x)=∫ |x·v| dρ_Z(v) is µ_Z=2ρ_Z. Multilinearity and continuity of mixed volume make this an integral representation in every zonoid slot.

Choose the s segment directions v_j in their zonoid blocks and let W_qt=|v_1∧···∧v_s|; write W_i for the wedge norm within block i. If the full wedge is zero the mixed volume with these segment slots is zero (their span has dimension less than their number). Otherwise let P project onto their orthogonal complement, of dimension k=n−s=q+2. The segment formula gives
\[
 V_n(K,L,B^n[q],S(v_1),\ldots,S(v_s))
 = \frac{k!}{n!} W_{qt}\,V_k(PK,PL,B^k[k-2]).
\]
This is the iterated one-segment extrusion identity: adding a length-ℓ segment increases n-volume by ℓ times (n−1)-volume of orthogonal projection (Fubini on interval fibers); take the multilinear coefficient and iterate, the projected segment lengths multiplying to the full wedge. The ball projects exactly to B^k.

By (1), W_{qt}≤∏W_i and V_1(PA)≤V_1(A), the last display is at most
\[
 \frac{q!\kappa_q}{n!}(\prod_i W_i)V_1(K)V_1(L).
\]
The width monotonicity follows also from conditional Jensen applied to h_A(G) and PG, using (3) in the corresponding dimensions. For each zonoid block,
\(\int W_i\,d\mu_{Z_i}^{\otimes\alpha_i}=\alpha_i!V_{\alpha_i}(Z_i)\):
insert just that block's segments with the remaining slots filled by B^n and compare the mixed volume and Steiner coefficient. Integration proves (2).

For equality in the nonzero case, the pointwise bound must be an equality throughout the product of measure supports whenever every block wedge is positive. Indeed the mixed volume integrand and block-product bound are continuous functions of the directions, and every relative open product of supports has positive product measure. For each block, any direction in its support can be extended to an independent α_i-tuple in that support, since its span is E_{Z_i} and dim E_{Z_i}≥α_i. Equality for such choices first forces full wedge=product of block wedges, which holds exactly when the block spans are pairwise orthogonal (orthonormal bases per block, then Hadamard for the combined basis matrix). Thus all E_{Z_i} are pairwise orthogonal. It next forces projection to preserve the widths of K,L. For clarity V_1(PA)=V_1(A) iff E_A⊂ran P: equality in conditional Jensen means that for almost every value of PG the function z↦h_A(PG+z) is affine on ker P. Indeed at such a value any supporting affine tangent of the convex function of z at z=0 has nonnegative gap and zero Gaussian integral, so the gap vanishes everywhere on ker P. As t→±∞ along z=tv for v∈ker P, homogeneity and continuity give h_A(v)+h_A(−v)=0. This proves the assertion; the converse is immediate after translation. Varying the independent block choices now forces K,L orthogonal to all E_{Z_i}, and equality in (1) on the complement forces E_K⊥E_L. Conversely these orthogonality conditions make every nonzero block integrand tight. If the right-hand side vanishes, (2) gives zero on both sides.

**Priority gate.** The Gaussian second-intrinsic-volume formula and the differentiation identity are explicitly prior, not claimed new. The 2011 source poses exactly the extension to non-zonoids, the 2014 paper confirms arbitrary/one-zonoid, and the 2021 preprint treats the stated zonoid/repeated-convex cases above. Targeted searches on the conjecture, exact covariance bridge and recent manuscript catalogues did not locate the arbitrary pair bound or the κ_q two-arbitrary result. Further cases of the 2011 conjecture (three or more arbitrary bodies) are not inferred.