# Gardner 8.6–8.7 near the ball: when translation changes the answer

Research proof, 18 December 2026. Not externally refereed.

**Theorem (local classification).** Fix \(n\ge3\), let \(m=n-1\), and let \(1\le i\le m\) be an integer. In a sufficiently small fixed high-Sobolev neighborhood of the unit ball, consider the star bodies \(L\) for which \(I_i^a L\) is homothetic to \(L\), where \(a=1\) or \(2\). Normalize \(|L|=|B|\).
* For one step, at **every** such \(i\), for each sufficiently small vector \(v\) there is a unique solution of center \(v\) near the ball. It is \(L=K_v+v\) for a smooth origin-symmetric positively curved convex \(K_v\). At \(v=0\) it is the ball; at every nonzero sufficiently small \(v\) it is not a ball. At \(i=m\) it is not even an ellipsoid.
* For two steps and \(i<m\), the same classification holds, with a different translated nonball branch.
* For two steps and \(i=m\), the only local solutions are origin-centered ellipsoids. In particular there is no small translated branch at the classical critical order.

The two branches and the critical obstruction are local statements, not classifications of arbitrary star bodies.

**Exact question and scope of prior work.** [Gardner, *Geometric Tomography*, 2nd ed. (2006), §0.2 p. 5](https://assets.cambridge.org/97805218/66804/excerpt/9780521866804_excerpt.pdf#page=5) explicitly defines a homothety as \(x\mapsto c x+t\) with \(c>0\). [Lin–Xiong, arXiv:2510.26381v3, §1, Problems 1–2](https://arxiv.org/html/2510.26381v3#S1) reproduce Gardner's Problems 8.6 and 8.7: which star bodies have \(I_i^2 L\), or \(I_i L\), homothetic to \(L\)? [Gardner's September 2026 update, pp. 35–36](https://faculty.gardner.wwu.edu/Update%20Version%203_0.pdf#page=35) expressly separates that wording from \(I_i^a L=c L\), the stronger premise used by [Milman–Shabelman–Yehudayoff, Invent. Math. 2025](https://link.springer.com/article/10.1007/s00222-025-01342-z) at the classical order and by [Lin–Xiong, Theorem 1.1](https://arxiv.org/html/2510.26381v3#S1) at lower orders. Those results give the **global centered** classifications and are not contradicted here. Targeted searches for noncentered homothetic fixed shapes and the two papers' citations did not locate the translated branches or the critical local obstruction.

## 1. The volume chart and exact translation

Write \(R\) for the equatorial probability Funk operator with spherical probability \(\sigma\). The radial function of \(I_i L\) is a dimension-dependent positive constant times \(R(\rho_L^i)\), including the classical \(i=m\). In formulas \(\overline{f}=\int f\,d\sigma\). Use the centered volume chart
\[
r(f)=\frac{1+f}{\|1+f\|_{L^n(\sigma)}},\qquad
f=\frac{r}{\overline r}-1,
\]
on even mean-zero small real \(f\in H^s(S^{n-1})\), for any fixed \(s>(n-1)/2+3\). Write \(K_f\) for the centered body with this radius. The \(C^2\) embedding makes all these radial graphs positively curved and convex when sufficiently near the ball. For instance their gauges are homogeneous of degree one and, on the tangent complement to the radial kernel, the Hessian is a small perturbation of the Euclidean norm's positive Hessian.

Let \(T_v r\) be the radial function of the translated set \(K_r+v\). With \(x\in S^{n-1}\), set
\[
G_{r,v}(x)=|r(x)x+v|,\qquad
\Phi_{r,v}(x)=\frac{r(x)x+v}{|r(x)x+v|}.
\tag{1}
\]
On a sufficiently small shell \(\|f\|_{H^s}\le\epsilon\), \(|v|\le v_0\), the latter is a \(C^1\)-near-identity diffeomorphism (local invertibility and degree one suffice) and \(T_v r=G_{r,v}\circ\Phi_{r,v}^{-1}\). Composition and inversion are continuous at this regularity, including for all real \(s>(n-1)/2+1\), by [Inci–Kappeler–Topalov, *On the regularity of the composition of diffeomorphisms*](https://arxiv.org/abs/1107.0488). The formula and Sobolev multiplication therefore give a uniform \(H^s\) bound for \(T_v r\) on the indicated fixed small shell; no \(H^s\) differentiability of translation is asserted.

The one-step output shape in the volume chart is
\[
F_{i,v}(f)=\frac{R((T_v r(f))^i)}{\overline{(T_v r(f))^i}}-1.
\tag{2}
\]
The two-step output shape is \(F_{i,0}(F_{i,v}(f))\): intermediate volume normalization does not matter by homogeneity of \(I_i\). Call either map \(P_v\), with \(a=1,2\) denoting the number of steps, and let \(M=iR\) on even mean-zero functions. Then \(DP_0(0)=M^a\). The Funk multipliers in degree \(2k\) are
\[
(-1)^k\prod_{b=0}^{k-1}\frac{2b+1}{n-1+2b}
\]
([Fish–Nazarov–Ryabogin–Zvavitch 2011, §2](https://www.math.kent.edu/~ryabogin/fishball.pdf)); in particular \(R\) is compact on \(L^2\) and gains \(\delta=(n-2)/2>0\) Sobolev derivatives. Both maps \(P_v\) consequently have uniformly bounded values in \(H^{s+\delta}\) on the shell. For two steps use (2) once and then the unshifted (power–Funk–normalization) formula, whose input is already \(H^{s+\delta}\) and uniformly positive after adding 1.

A solution of the original homothety must be centrally symmetric about a point \(v\), because \(I_i^a L\) is even about zero and a homothety carries the symmetry center to zero. Its centered translate \(K=L-v\) solves exactly \(P_v(f)=f\) in this chart. Conversely this equation gives \(I_i^a L=c(L-v)\), which is a homothety of \(L\) in Gardner's convention. If \(L\) is near the ball, \(|v|\) is small: \(h_L(u)-h_L(-u)=2v\cdot u\) for its support function \(h_L\), and \(h_L\) is near 1. The centered translate remains near in \(H^s\) by (1). Thus this chart captures all the stated local cases.

## 2. Weak differentiation and a closed strong shell

For a \(C^2\)-small radial graph, put \(N_r(x)=(r(x)x-\nabla_{\!S}r(x))/\sqrt{r^2+|\nabla_{\!S}r|^2}\). For a direction \(h\) of variation of the radius, differentiate the translated point in its fixed direction \(u=\Phi_{r,v}(x)\), and take its inner product with \(N_r(x)\), which kills the tangential motion of \(x\). This gives the exact directional derivative
\[
D(T_v r)[h] (u)
 = b_{r,v}(u)\,h(\Psi_{r,v}(u)),\qquad
 b_{r,v}(u)=\frac{x\cdot N_r(x)}{u\cdot N_r(x)},\quad x=\Psi_{r,v}(u)=\Phi_{r,v}^{-1}(u).
\tag{3}
\]
The denominator stays bounded below; \(\|b_{r,v}-1\|_\infty\to0\) and \(\Psi_{r,v}\to\operatorname{id}\) in \(C^1\), uniformly as \(\|f\|_{H^s}+|v|\to0\). Derivatives here certainly exist along any \(H^s\) affine segment in the chart, by the ordinary scalar implicit formula or (1) in \(C^1\).

Define \(C_\Psi h=h\circ\Psi\) on \(L^2(\sigma)\). Uniform \(C^1\)-closeness makes both \(C_\Psi\) and \(C_\Psi^*\) uniformly bounded, with
\[
C_\Psi^*h=(h\circ\Psi^{-1})\,\operatorname{Jac}_{\sigma}(\Psi^{-1}).
\]
In particular \(C_\Psi^*h\to h\) in \(L^2\) for every smooth \(h\), uniformly over these near-identity diffeomorphisms, hence for every \(h\) by density. Approximate the compact operator \(R\) in \(L^2\) operator norm by its finite spherical-harmonic spectral truncation. Uniform convergence of \(C_\Psi^*\) to identity on the unit sphere of that fixed finite-dimensional range, plus the uniform bound on the discarded remainder, gives
\[
\|R C_\Psi-R\|_{2\to2}=\|(C_\Psi^*-1)R\|_{2\to2}\longrightarrow 0 .
\tag{4}
\]
This is **not** an operator-norm claim for \(C_\Psi\) itself. In (2), differentiation before the last scalar normalization yields \(R M_e C_\Psi D r(f)\), with a multiplier \(e\to i\) uniformly, by (3). The chart derivative \(D r(f)\) tends in \(L^2\) operator norm to the identity on the mean-zero subspace: its additional term is a rank-one functional with density close to 1, hence small there. Final scalar normalization subtracts the mean at the base point, and its derivative depends continuously in \(L^2\) operator norm on the uniformly close positive input and denominator. Thus (4) proves
\[
\|D P_v(f)-M^a\|_{2\to2}\longrightarrow0
\quad\text{uniformly as }\ \|f\|_{H^s}+|v|\to0
\tag{5}
\]
on the mean-zero even subspace. For \(a=2\) compose the two bounded derivatives; \(F_{i,v}(f)\to 0\) uniformly and in \(H^s\) by (1)–(2) and the stated Sobolev continuity. Formula (5) is only used for variation along high-regularity segments, with an \(L^2\) bound on directions. Integrating those derivatives justifies the weak metric Lipschitz estimates below even at the lowest Sobolev gain \(1/2\) in \(n=3\).

For \(a=1\) at every \(i\), and \(a=2\) for \(i<m\), \(1-M^a\) is boundedly invertible on even mean-zero \(L^2\) and all even mean-zero \(H^t\) by the multipliers above. For example the degree-two multiplier of \(M\) is \(-i/m\), never \(+1\), and higher absolute multipliers are at most \(3/(n+1)\). Set
\[
S_v(f)=(1-M^a)^{-1}(P_v(f)-M^a f).
\tag{6}
\]
Choosing the base shell small, (5) makes this a contraction with \(L^2\) Lipschitz factor at most \(1/2\) on that whole convex shell. Also \(\|S_v(0)\|_2=O(|v|^2)\), as computed in §3. Choose \(D\) twice a bound on the coefficient in that estimate. Then \(S_v\) preserves the \(L^2\) radius \(D|v|^2\) within the shell. Independently (2), (6) and the Funk gain give \(\|S_v(f)\|_{H^{s+\delta}}\le C\) uniformly on the whole fixed shell. Interpolation gives
\[
\|S_v(f)\|_{H^s}\le C'\,\|S_v(f)\|_2^{\,\delta/(s+\delta)}
                 \|S_v(f)\|_{H^{s+\delta}}^{\,s/(s+\delta)}
\le C'' |v|^{\,2\delta/(s+\delta)}.
\]
Take \(v_0\) smaller so this last bound is at most \(\epsilon\). The intersection of the \(H^s\) shell and the \(L^2\) ball is complete for \(L^2\) (the \(H^s\) norm is lower semicontinuous there by weak compactness). Hence Banach contraction yields a fixed point, unique even on the whole \(H^s\) shell wherever a fixed point is present. Its equation, (1) and the Funk gain raise its Sobolev regularity by at least \(\delta\) each time, so it is smooth. It tends to zero in \(H^s\) as \(v\to0\) by the displayed interpolation. Taking any larger fixed \(s\) gives the same local branch by uniqueness on a lower-order shell, with possibly a smaller parameter neighborhood. Thus the examples can approach the ball in any stipulated \(C^k\) norm. Invariance under rotations fixing \(v\) and the symmetry \(v\mapsto-v\) of (2) for even \(r\) also show that the centered shape is a body of revolution and the same for \(v\) and \(-v\).

## 3. The quadratic forcing, distinct branches, and nonellipsoids

For translated unit-ball input, (1) is explicitly
\[
T_v 1(x)=v\cdot x+\sqrt{1-|v|^2+(v\cdot x)^2}.
\]
Its \(i\)-th power has quadratic expansion \(1+i(v\cdot x)-i|v|^2/2+i^2(v\cdot x)^2/2\); all odd powers in \(v\) disappear after \(R\) because \(R\) averages antipodal pairs. With \(Q_v(u)=(v\cdot u)^2-|v|^2/n\), a degree-two harmonic, the equatorial second moment and the quotient in (2) give uniformly
\[
F_{i,v}(0)=-\frac{i^2}{2m}Q_v+O(|v|^4),\qquad
F_{i,0}(F_{i,v}(0))=+\frac{i^3}{2m^2}Q_v+O(|v|^4).
\tag{7}
\]
In the second calculation the first-order multiplier of \(F_{i,0}\) on degree two is \(-i/m\), and the unshifted formula is smooth on the positive \(C^0\) cone. In particular the fixed chart functions from §2 satisfy
\[
f_v=\begin{cases}
-\dfrac{i^2}{2(m+i)} Q_v+o_{L^2}(|v|^2), & a=1,\\[5pt]
+\dfrac{i^3}{2(m^2-i^2)} Q_v+o_{L^2}(|v|^2), & a=2,\ i<m.
\end{cases}
\tag{8}
\]
To see this subtract \(P_v(0)\) in the fixed equation and use (5) along the segment to \(f_v\); the derivative error is \(o(1)\) since \(\|f_v\|_{H^s}+|v|\to0\), while \(\|f_v\|_2=O(|v|^2)\). Division by the degree-two eigenvalue of \(1-M^a\) yields (8). As \(\|Q_v\|_2\) is a fixed positive multiple of \(|v|^2\), neither branch is round for small nonzero \(v\).

For the classical one-step branch a stronger conclusion follows. If \(K_v\) were an ellipsoid, write its positive matrix as \(Q\), so its squared radial function is \(1/(u^TQ^{-1}u)\). The central section formula for its translate \(K_v+v\), obtained by taking the affine preimage in the unit ball, gives a squared intersection-body radius proportional to
\[
\frac{(u^T(Q-vv^T)u)^m}{(u^TQ u)^{m+1}}.
\]
Thus \(I(K_v+v)=c K_v\) would give a homogeneous polynomial identity
\[
(u^T(Q-vv^T)u)^m (u^TQ^{-1}u)=c'(u^TQ u)^{m+1}.
\]
The three quadratic forms are positive definite (the origin is interior to \(K_v+v\)), hence irreducible over \(\mathbb R\). Unique factorization forces \(Q-vv^T\) proportional to \(Q\); this is impossible for nonzero \(v\) since their difference has rank one. This rules out any ellipsoid for the original translated solution as well.

## 4. The critical two-step obstruction

Suppose \(i=m,\ a=2\). We may put the centered shape \(K_f\) into the affine gauge \(\Pi_2 f=0\), where \(\Pi_2\) is the degree-two projection. Indeed act by \(\exp Q\), with \(Q\) symmetric trace-free small; at \(K=B,Q=0\) the derivative of the degree-two chart component is \(Q\mapsto u\cdot Q u\), an isomorphism. Its derivative is continuous in \(Q\) and the centered radial function in the \(C^2\) topology (use the explicit radial formula for a linear map), so the finite-dimensional inverse function theorem with a parameter, or its contraction proof, gives such \(Q\) uniformly near the ball. The transformed radial graph remains \(H^s\)-close when the original is close. Under \(A=\exp Q\), the body \(L=K+v\) becomes \(AK+Av\). The exact covariance \(I(A L)=A^{-T} I L\) for determinant-one \(A\) holds also without central symmetry; applying it twice gives \(I^2(A L)=A I^2 L\). Thus the gauged equation is still the same homothety, with center \(Av\), and that center is nonzero if \(v\) was.

In the gauge write \(w=f\) and \(W=\{\text{even mean-zero functions of degrees }\ge4\}\). On \(W\), \(1-M^2\) is boundedly invertible. The projected fixed equation and (5) give
\[
\|w\|_2\le C\|\Pi_W P_v(0)\|_2+\tfrac12\|w\|_2
\]
after shrinking the shell; this uses only segment integration, exactly as in §2. By (7), \(\Pi_W P_v(0)=O(|v|^4)\), hence \(\|w\|_2=O(|v|^4)\). But the degree-two equation would require \(0=\Pi_2P_v(w)\). The uniform derivative bound and (7) give
\[
\Pi_2P_v(w)=\frac{m}{2}Q_v+O_{L^2}(|v|^4),
\]
nonzero for small nonzero \(v\). Thus \(v=0\), and then the same projected bound gives \(w=0\), so undoing the affine gauge gives a centered ellipsoid. Every centered ellipsoid is a solution by covariance. This proves the local critical classification, without needing to make any assertion about large translated inputs.
