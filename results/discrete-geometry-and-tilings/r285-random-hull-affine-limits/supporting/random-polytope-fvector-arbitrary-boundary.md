# Arbitrary-boundary affine-surface-area asymptotics and adjacent increments for the expected f-vector

Research note, 17 December 2026. **Not all-sample monotonicity on all K.** The leading-power formula below holds for every convex K, including zero affine surface area; in the latter case it asserts a little-o bound at the displayed scale rather than the leading scale of the count. The adjacent difference gives strict eventual monotonicity of every face number when the affine surface area is positive. No eventual sign is claimed at zero affine surface area.

Let K be any full-dimensional compact convex body in \(\mathbb R^d\), d≥2, of volume V. Let P_n be the hull of n independent uniform points of K. Write \(\gamma=(d-1)/(d+1)\), and let \(\Omega(K)\) be its generalized affine surface area. For every \(k=0,\ldots,d-1\) there is a positive universal \(c_{d,k}\), the same constant as in the smooth-body expected f-vector asymptotic, such that
\[
n^{-\gamma}\mathbb E f_k(P_n)\longrightarrow c_{d,k}\frac{\Omega(K)}{V^\gamma},
\qquad
n^{1-\gamma}\!\left(\mathbb E f_k(P_{n+1})-\mathbb E f_k(P_n)\right)
\longrightarrow\gamma\,c_{d,k}\frac{\Omega(K)}{V^\gamma}.
\tag{1}
\]
The dimension constants can be read from the unit-ball case (e.g. the formula of Kabluchko–Thäle–Zaporozhets); the proof does not claim them as new. The load-bearing external inputs are classical angle expansion and affine Blaschke–Petkantschin, Alexandrov differentiability and curvature density, and Schütt 1994 for just the scalar vertex coordinate. No smooth-body asymptotic is needed beyond calibrating/checking names of constants.

## 1. Positive densities for each face count

Recall the exact general angle–section formula from [the all-face angle–section companion, §§2–3](../../s1075-vu-near-ellipsoid-f-vector/PROOF.md). For p in \([k+1,d]\), write \(T_{p,k}(P)\) for the sum, over (p−1)-faces F of P, of the external angle at F times \(U_{p,k}(F)=\sum_{G\in\mathcal F_k(F)}\beta(G,F)\), its total internal k-angle. The conic Gauss–Bonnet formula gives
\[
f_k(P)=2\sum_{\substack{k+1\le p\le d\\p\equiv d\pmod 2}}T_{p,k}(P).
\tag{2}
\]
For a fixed oriented unit normal u, let \(S(u,w)\) be the (d−1)-dimensional section cutting off fraction w of volume on the *lower* side, and use Euclidean affine section coordinates. Put m=d−1 and
\[
J_{p,k}(S)=\int_{S^p}\Delta_{p-1}(x_1,\dots,x_p)U_{p,k}([x_1,\dots,x_p])\,dx,\quad
F_{p,k}(S)=J_{p,k}(S)/|S|,\quad
R_{p,k}(u,w)=F_{p,k}(S(u,w))/w^{p-1}.
\]
The p=1 convention is \(\Delta_0=1,\ U_{1,0}=1\). Extend integrands by zero on affinely dependent anchors when p≥2. All quantities are nonnegative. For constants \(a_{d,p}>0\), independent of K,n,k, the exact expression is
\[
\mathbb E T_{p,k}(P_n)=a_{d,p}V^{1-p}\int_{\mathbb S^{d-1}}\int_0^1 R_{p,k}(u,w)\,\beta_{p,n}(w)\,dw\,du,\qquad
\beta_{p,n}(w)=\frac{(n)_p}{\Gamma(p)}w^{p-1}(1-w)^{n-p}.
\tag{3}
\]
Here \((n)_p=n(n-1)\cdots(n-p+1)\). For recall, Kabluchko–Thäle–Zaporozhets [Propositions 2.1 and 2.2](https://arxiv.org/abs/1805.01338) give the affine BP and angle identities. In (3), condition on p anchor points; the external angle is an average over unit normals perpendicular to their affine span. The other n−p points lie on the exposed upper side with probability \((1-w)^{n-p}\). BP in dimension d gives determinant exponent d−p+1; reorder the Haar flag to choose u first and the anchor (p−1)-flat in its hyperplane second, decomposing its translation as height plus tangent translation. Reverse BP within that (d−1)-hyperplane uses exponent d−p. This leaves one power \(\Delta_{p-1}\) and the internal angles inside the joint section integral. Finally \(dt=V\,dw/|S|\) and \(\binom np\int_0^1 w^{p-1}(1-w)^{n-p}dw=1/p\). The sample hull is almost surely simplicial, justifying the \(\binom np\) anchors and (2)–(3).

## 2. John ellipsoid comparison controls all angle weights by the vertex weight

For every m-dimensional convex section S and \(1\le p\le m+1,\ 0\le k\le p-1\),
\[
J_{p,k}(S)\le C_{d,p,k}\,J_{p,0}(S).
\tag{4}
\]
We prove this uniformly even as S becomes arbitrarily eccentric.

Let \(B^m\) be the unit ball and E its image under the invertible linear map A. Then
\[
J_{p,k}(E)=|\det A|^p
\left(\int_{\mathrm{Gr}(m,p-1)}\operatorname{Jac}_{p-1}(A|_L)\,dL\right) J_{p,k}(B^m),
\tag{5}
\]
with normalized Grassmann probability and the zero-dimensional Jacobian one. Crucially the factor is independent of k. For a fixed affinely independent ball anchor tuple, let \(L_0\) be the direction space of its affine span, and apply an auxiliary Haar orthogonal map O before A. The image \(L=O L_0\) is Haar in the Grassmannian, and conditional on L the restriction \(O|_{L_0}\) is a uniform isometry onto L (by Haar invariance under the stabilizer). The affine translation of the anchor is irrelevant to angles and simplex volume. The (p−1)-volume distortion is then the fixed \(\operatorname{Jac}_{p-1}(A|_L)\). Each internal angle is the solid angle of its tangent cone C in \(L_0\), allowing lineality when k>0. Conditional on L, take a standard Gaussian g in \(AL\) independent of the internal rotation. The average over O of its membership in \(AO C\) equals the original angle: for every nonzero g, \(O^{-1}(A|_L)^{-1}g\) has uniform direction in \(L_0\). The zero-dimensional case p=1 is immediate. Integrate over tuples and use their rotational invariance; the variable change A on the p points contributes \(|\det A|^p\). This proves (5).

By John's theorem choose an ellipsoid E centered at c with \(E\subset S\subset c+m(E-c)\). The positive integrands make J inclusion-monotone, and homogeneity of J on m-dimensional domains is \(dp-1\). Hence
\[
J_{p,k}(S)\le m^{dp-1}J_{p,k}(E)
\le m^{dp-1}\frac{J_{p,k}(B^m)}{J_{p,0}(B^m)}J_{p,0}(S),
\]
where the denominator is positive (all nondegenerate anchors have positive internal vertex angles). This proves (4), hence the same domination of ratios R and the nonnegative densities below. For p=d, (5) simplifies to \(F_{d,k}(A B^m)=|\det A|^d F_{d,k}(B^m)\).

## 3. Pointwise cap asymptotics at almost every normal, including rank defect

Use the outward normal v=−u for the cap and put its supporting point at zero, with v as last orthonormal axis. At almost every v the homogeneous support function H of K has an Alexandrov second derivative, and H is differentiable there, so the support point is unique. This a.e. statement on the sphere follows from Alexandrov in ambient space by homogeneity and polar Fubini. In tangent coordinates z and last coordinate \(x_d\), put \(f(b)=H(v+b)\) after the translation, for \(b\in v^\perp\). It has
\[
f(b)=\tfrac12 b^\top B b+o(|b|^2),\quad B\succeq0.
\tag{6}
\]
Here \(B=D^2H(v)|_{v^\perp}\), the spherical curvature matrix in homogeneous support coordinates. Denote by \(S_t\) the section at depth t, \(x_d=-t\), and by \(A_t\) its m-volume, \(W(t)=\int_0^t A_s ds\), \(w=W/V\).

For z in \(S_t\) and fixed \(\xi\in v^\perp\), the supporting inequality with \(b=\sqrt t\,\xi\) gives
\[
(z/\sqrt t)\cdot\xi\le1+\tfrac12\xi^\top B\xi+o(1).
\tag{7}
\]
The \(2m\) signed coordinate tests bound \(S_t/\sqrt t\) in a fixed ball for small t (the bound may depend on the normal); hence \(W(t)\le C_v t^{(d+1)/2}\). All subsequential limits of points in \(S_t/\sqrt t\) satisfy (7) for every ξ, and belong to
\[
E_B=\{z\in{\rm range}\,B:z^\top B^\dagger z\le2\},
\]
by maximizing the quadratic conjugate, with pseudoinverse \(B^\dagger\).

If \(B>0\) the entire rescaled section converges in Hausdorff distance to \(E_B=\sqrt2\,B^{1/2}B^m\). To prove the lower inclusion, fix \(\xi\) with \(\xi^\top B\xi/2=1\) and choose a support point of K at normal \(v+\sqrt t\,\xi\), which need not be unique. For any \(g\in\partial f(b)\), (6) implies \(g=B b+o(|b|)\) as \(b\to0\): use the convex difference quotients at \(b\pm\epsilon|b|e\), where e ranges over a tangent orthonormal basis, take limsup at fixed ε>0 and then ε→0. The tangent coordinate of the chosen support point is such a subgradient, and the equation \(x_d+b\cdot z=f(b)\) shows it has horizontal component \(\sqrt t B\xi+o(\sqrt t)\) and depth \(t+o(t)\). To adjust to depth t, if the point is deeper, take its segment toward zero; if shallower, take its segment to a fixed interior point of positive depth. The required correction of the horizontal component is \(o(\sqrt t)\) in either case (the second segment coefficient is o(t)). Thus points approaching every boundary point of E_B occur, and convexity plus the upper inclusion yields Hausdorff convergence. If B is singular, the upper inclusion and boundedness alone imply \(A_t/t^{m/2}\to0\), since all sections then lie in shrinking neighborhoods of a compact set of m-volume zero.

For every u where (6) holds, the cone from the supporting point gives \(W(t)\ge tA_t/d\). The bounded diameter of \(S_t/\sqrt t\) and the bounded angle sum give
\[
F_{p,k}(S_t)\le C_v A_t^{p-1}t^{(p-1)/2},\qquad
R_{p,k}(u,w)\le C'_v w^{-(p-1)/(d+1)}
\quad (w\downarrow0).
\tag{8}
\]
The second inequality uses \(W\ge tA_t/d\), then \(w\le C_v t^{(d+1)/2}/V\). For p=d and singular B, also \(\Delta_m\le A_t\), so \(F_{d,k}\le \binom d{k+1} A_t^d\). Now \(w^\gamma R_{d,k}(u,w)\le C_v A_t/t^{m/2}\to0\). At full-rank B, Hausdorff convergence to full-dimensional E_B gives convergence of rescaled volume and J (indicators converge off the limit boundary, integrands bounded on a fixed ball), hence
\[
\begin{aligned}
A_t&\sim |E_B|\,t^{m/2},&
w&\sim \tfrac{2|E_B|}{(d+1)V}\,t^{(d+1)/2},\\
F_{d,k}(S_t)&\sim F_{d,k}(E_B)\,t^{dm/2},&
w^\gamma R_{d,k}(u,w)&\longrightarrow
F_{d,k}(E_B)\left[\tfrac{2|E_B|}{(d+1)V}\right]^{\gamma-m}.
\end{aligned}
\tag{9}
\]
By (5) the last expression equals a positive dimension/k constant times \(V^{m-\gamma}(\det B)^{d/(d+1)}\). Indeed the ellipsoid determinant \(|\det(\sqrt2 B^{1/2})|\) has power \(d+\gamma-m=1+\gamma\).

The area-measure density \(f_K(v)\) equals \(\det B\) almost everywhere; see [Howard–Hug, Nakajima's problem, §2 and Lemma 2.1](https://people.math.sc.edu/howard/Reprints/nakajima.pdf), or Colesanti–Hug, JLMS 71 (2005), 221–235. The possibly singular part is not being identified with a density. The spherical formula
\[
\Omega(K)=\int_{\mathbb S^{d-1}} f_K(v)^{d/(d+1)}\,dv
\tag{10}
\]
holds for arbitrary convex bodies; take \(\phi(t)=t^{1/(d+1)}\) in [Ludwig, General Affine Surface Areas, Theorem 5](https://dmg.tuwien.ac.at/ludwig/gasa.pdf), translating an interior point to zero if necessary. The support factors in Ludwig's formulation cancel for this \(\phi\). No global curvature bound is used in (6)–(10).

## 4. Schütt saturation transfers all the local limits to L¹

For \(x>0\), let
\[
g_{p,k,n}(u,x)=n^{-\gamma}\,a_{d,p}V^{1-p} R_{p,k}(u,x/n)\,
\frac{\beta_{p,n}(x/n)}{n}\,{\bf1}_{x<n}.
\]
Its integral is \(n^{-\gamma}\mathbb E T_{p,k}(P_n)\). The rescaled beta kernel tends pointwise to \(x^{p-1}e^{-x}/\Gamma(p)\). By (8) the normalized pointwise limit is zero for p<d, and by (9) its p=d limit is
\[
g_{d,k}(u,x)=b_{d,k}V^{-\gamma} f_K(-u)^{d/(d+1)}
\,\frac{x^{d-1-\gamma}e^{-x}}{\Gamma(d)}
\tag{11}
\]
for a positive dimension/k constant \(b_{d,k}\). Define \(G_{k,n}=2\sum_{p\ge k+1,\,p\equiv d(2)}g_{p,k,n}\). Its pointwise limit is \(G_k=2g_{d,k}\).

By [Schütt, Random Polytopes and Affine Surface Area, Theorem 1](https://arxiv.org/abs/math/9302210) and Efron's identity, \(\int G_{0,n}=n^{-\gamma}\mathbb E f_0(P_n)\to c_{d,0}\Omega(K)/V^\gamma\) for **every** convex K. The constant multiplying \(\Omega(K)/V^\gamma\) in \(\int G_0\) is exactly this \(c_{d,0}\). Calibrate on the unit ball, where (8) has one constant independent of u and all \(0<w<1\) (use explicit spherical sections or a fixed outer tangent ball and the same cap inequality), so the pointwise density convergence there is dominated by \(C\sum_p x^{p-1-(p-1)/(d+1)}e^{-x/2}\) and is integrable. This identifies the constant without assuming an all-face result. Equation (10) then gives \(\int G_{0,n}\to\int G_0\) on the original K. By Scheffé, \(G_{0,n}\to G_0\) in \(L^1(du\,dx)\), including when \(\Omega(K)=0\).

By (4), \(0\le g_{p,k,n}\le C_{d,p,k}g_{p,0,n}\); each p in \(G_{k,n}\) also occurs in the vertex sum. Therefore \(0\le G_{k,n}\le C_{d,k}G_{0,n}\). This, vertex L¹ convergence, and the pointwise limit imply \(G_{k,n}\to G_k\) in L¹. For example subtract a dominating multiple of \(G_{0,n}\) and apply Fatou to both \(G_{k,n}\) and the nonnegative difference, then invoke Scheffé. Integrating (11) proves the first assertion of (1). By the same ball calibration the constants agree with Reitzner's smooth-body constants; a ball-only exact expression is in Kabluchko–Thäle–Zaporozhets [Theorem 1.8 and formula (1.6)](https://arxiv.org/abs/1805.01338).

## 5. Adjacent increments with controlled signed tails

At the same w, the exact adjacent beta ratio is
\[
\beta_{p,n+1}(w)-\beta_{p,n}(w)=
\beta_{p,n}(w)\frac{p-(n+1)w}{n+1-p}.
\]
Thus \(n^{1-\gamma}\) times the adjacent difference of \(\mathbb E T_{p,k}\) is the integral against \(g_{p,k,n}(u,x)\) of \(n[p-(1+1/n)x]/(n+1-p)\), a function converging to \(p-x\) and bounded uniformly by \(C_d(1+x)\) for n≥2d. The \(1+x\) tail is harmless despite no pointwise global geometric bound on R. For \(j=\lfloor n/2\rfloor\) and \(0<x<n\), compare the two densities at \(w=x/n\):
\[
g_{p,k,n}(u,x) \le C_d e^{-x/2} g_{p,k,j}(u,jx/n).
\tag{12}
\]
Indeed the common cap ratio cancels, leaving \((j/n)^{1+\gamma}(n)_p/(j)_p\) times \((1-w)^{n-j}\le e^{-x/2}\). For n large, \(n/j\) is bounded and \(\int g_{p,k,j}\) is bounded by (4) and the Schütt vertex asymptotic. It follows that \(\int_{x>L}(1+x)g_{p,k,n}\to0\) uniformly as L→∞ (in large n), by the supremum of \((1+x)e^{-x/2}\) in that tail. Each \(g_{p,k,n}\) individually converges in L¹ by the same domination as above. Passing to the limit first on bounded x and then using (12), all p<d vanish and the p=d limit is the integral of \((d-x)g_{d,k}\). The gamma recurrence gives
\[
\int_0^\infty (d-x)\,x^{d-1-\gamma}e^{-x}dx = \gamma\Gamma(d-\gamma).
\]
Using (2) and (11) proves the second assertion of (1).

## 6. Scope and priority boundary

Schütt's 1994 theorem already gives the first limit for k=0 in every convex body. In [*Random Polytopes*, Oberwolfach Report 56/2006, p. 3325, §1](https://ems.press/content/serial-article-files/46086#page=5), Matthias Reitzner explicitly asked about the corresponding general-convex-body extension to the other face dimensions. The first limit in (1) gives that extension, and the second controls adjacent sample sizes. [Reitzner 2005, Adv. Math. 191, 178–208](https://doi.org/10.1016/j.aim.2004.03.006), Theorem 4, gives all-face first moments under smooth positive curvature; both the 2020/21 constant papers and the 2024 [Besau–Gusakova–Thäle work](https://arxiv.org/abs/2411.19163) cite that scope. The latter establishes intermediate orders for block products, generally with \(\Omega=0\), not the all-boundary leading-power and derivative limits. [Devillers–Glisse–Goaoc–Moroz–Reitzner 2013](https://arxiv.org/abs/1211.7020) establish eventual strict monotonicity of facets from a positive power asymptotic, not the all-k adjacent asymptotic on arbitrary K. Checking the exact f-vector asymptotic and adjacent differences against current primary literature is still a priority screen, not proof of novelty. The directional frustum barrier rules out extending the separate all-n near-ellipsoid proof direction-by-direction; it causes no conflict with the mass-transfer argument or (1). In particular (1) leaves both small n and the eventual sign on general zero-affine-surface-area K unresolved.
