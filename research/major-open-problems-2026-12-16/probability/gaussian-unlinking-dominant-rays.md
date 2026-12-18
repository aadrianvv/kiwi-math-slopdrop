# Dominant-ray rigidity for nonseparable Gaussian polynomials

Research draft, 18 December 2026. Companion to the separable and radial-block U-conjecture result, using a different method and allowing genuine cross terms in one input block.

Let \(X=X_E+Y\) be standard normal on \(E\oplus E^\perp=\mathbb R^n\), with \(k=\dim E\ge2\). Take a polynomial \(P(X_E)\) of degree \(m\ge2\), decomposed as \(P=P_m+P_{m-1}+\cdots\) by homogeneous degree, and an unrestricted real polynomial \(Q(X_E,Y)\). Assume only
\[
 \mathbb E[\,Q(X)^2\mid P(X_E)\,]=\mathbb E[Q(X)^2].
 \tag{1}
\]
For either sign \(\sigma\in\{+1,-1\}\) with \(M_\sigma=\max_{\theta\in S(E)}\sigma P_m(\theta)>0\), suppose all maximizing unit vectors have negative definite constrained Hessian on \(S(E)\). Of these vectors, keep those maximizing \(\sigma P_{m-1}\).

**Theorem.** Under (1), for every sign satisfying the preceding hypothesis, \(Q\) is constant on lines parallel to each kept unit vector. Hence \(Q\) is independent as a polynomial of their linear span. If their combined span is \(E\), this proves the U-conjecture for this \(P\) with an arbitrary ambient polynomial \(Q\). If the span is smaller, the general conclusion is only that these directions are omitted; no decomposition/deconvolution of nonseparable lower terms is used.

**Scope and prior.** [Hong–Hu, §1](https://arxiv.org/pdf/2012.14568#page=1) give the exact Kagan–Linnik–Rao 1973 problem and the known \(n=2\) ambient result, plus convex cases. Here the input can be two-dimensional with *arbitrary ambient dimension* and the other input arbitrary and potentially nonconvex. Targeted searches for leading-extremal localization and the binary-input/arbitrary-output case returned no exact match. The U-conjecture itself is not resolved.

## Proof: sharp enough upper tail and an equally likely tube

Replace \(P\) by the selected \(\sigma P\), preserving (1), and write \(M=\max P_m>0\), \(r=(t/M)^{1/m}\). Denote the finite maximizing vectors by \(u_i\). They are finite because each is isolated and the closed maximizer set is compact. For \(\theta\) in small fixed neighborhoods of these vectors \(P_m(\theta)\) is positive and bounded below. The threshold \(\{P(\rho\theta)>t\}\) on that ray is \(\{\rho>R_\theta(r)\}\) for \(t\) large, with the uniform expansion
\[
 R_\theta(r)=r s(\theta)+b(\theta)+O(r^{-1}),\quad
 s(\theta)=\left(\frac{M}{P_m(\theta)}\right)^{1/m},
 \quad b(\theta)=-\frac{P_{m-1}(\theta)}{m P_m(\theta)}.
 \tag{2}
\]
Indeed the derivative in \(\rho\) is positive once \(\rho\) exceeds a uniform bound, and lower \(\rho\) cannot reach the growing threshold. Dividing the root equation by \(r^m\) and using the implicit-function theorem in \(r^{-1}\) on the compact neighborhoods, the first derivative of \(R_\theta/r\) at zero is \(b(\theta)\). Away from the neighborhoods there is a fixed gap \(P_m(\theta)\le M-\epsilon\). The polynomial growth bound on the lower terms shows that any \(\rho\) achieving the threshold there is at least \((1+\epsilon')r\) for some fixed \(\epsilon'>0\): choose \(0<\epsilon'\) with \((1+\epsilon')^m\max(M-\epsilon,0)<M\), bound the lower terms by \(O(1+\rho^{m-1})\), and compare for \(\rho\le(1+\epsilon')r\).

Put \(b_*=\min_i b(u_i)\), which selects the stipulated \(P_{m-1}\) winners. Near \(u_i\), negative definiteness gives \(s(\theta)^2-1\ge c\,\operatorname{dist}(\theta,u_i)^2\). Smoothness and \(s(u_i)=1\) give \(s(\theta)b(\theta)\ge b_*-C\,\operatorname{dist}(\theta,u_i)\). Squaring (2) and completing the square therefore yields, uniformly on the neighborhood,
\[
 \frac{R_\theta(r)^2}{2}
 \ \ge\ \frac{r^2}{2}+r b_*+c' r^2\operatorname{dist}(\theta,u_i)^2-C'.
\]
The Gaussian radial tail on \(E\) is bounded by \(C R^{k-2}e^{-R^2/2}\) for \(R\ge1\) (integrate the radial density), and \(R_\theta(r)\asymp r\) uniformly in the neighborhoods. Integrating over the direction on \(S(E)\) contributes \(O(r^{-(k-1)})\) from the quadratic exponent near each \(u_i\). The contribution away from them is exponentially smaller by the \((1+\epsilon')r\) radius bound. Thus
\[
 \Pr(P(X_E)>Mr^m)
 \le C r^{-1} e^{-r^2/2-r b_*}.
 \tag{3}
\]

Fix now a winning \(u_i=u\). If \(Q\) has positive degree \(j\) in the coordinate parallel to \(u\), choose a compact box of positive measure in \(z\in E\cap u^\perp\) and \(y\in E^\perp\), where the leading coefficient in that coordinate is bounded in absolute value away from zero. Such a box exists by nonvanishing and continuity; if a complementary space is zero-dimensional use its unit mass. All lower coefficients are bounded on this box. In the tube
\[
 X_E=(r+b_*+\delta/r)u+z,\qquad \delta\in[D,D+1],
 \tag{4}
\]
take \(D\) a fixed sufficiently large constant. The gradient of \(P_m\) at \(u\) is \(m M u\) by homogeneous Euler and stationarity. A Taylor expansion of each homogeneous component about \(u\) now gives
\[
 P(X_E)=Mr^m + (mM b_*+P_{m-1}(u))r^{m-1}
        +(mM\delta+O(1))r^{m-2}+O(r^{m-3}).
\]
The middle term is zero. The bounded term multiplying \(r^{m-2}\) depends on \(b_*,z\) and the homogeneous components but not on \(\delta\), since the latter first enters at order \(r^{-2}\) in \(X_E/r\). The last error is uniform on the chosen box for any fixed \(D\). This makes every sufficiently large tube (4) lie in \(P>Mr^m\). On that tube \(|Q|\ge c r^j\). The probability of (4) and the chosen transverse boxes is at least \(c' r^{-1} e^{-r^2/2-r b_*}\) by the independent Gaussian axial and transverse coordinates and the interval of axial length \(1/r\). Combining with (3), \(\mathbb E[Q^2\mid P>Mr^m]\) grows at least as a positive constant times \(r^{2j}\), contradicting (1). Thus \(Q\) has zero degree in each winning direction, and consequently in their span. This proves the theorem.

## Exact full-unlinking cases

* **A genuinely nonseparable binary block.** If \(\dim E=2\), \(m\) is even, and the top binary form takes both signs and has only nondegenerate global extrema on the circle, apply both signs. At least one positive maximum line and one negative minimum line survive the lower-degree selection. These lines are distinct since an even homogeneous form has the same value on both unit vectors on any one line. Their span is \(E\). This includes arbitrary lower mixed terms and gives full unlinking in all ambient dimensions. The nondegeneracy condition holds for a generic sign-indefinite even binary form in this scope: add small homogeneous perturbations whose circle restrictions are \(\cos 2\theta\) and \(\sin 2\theta\); transversality of the derivative with respect to these two parameters and the elementary regular-value theorem give Morse restrictions for almost all small parameters.
* **Cross terms in every dimension.** For \(k\ge2\) and \(\epsilon>0\), take top form \(P_4=\sum_i x_i^4-\epsilon\sum_{i<j}x_i^2x_j^2\) on \(E\), any cubic part vanishing at the coordinate axes, and arbitrary lower terms. The maxima on the sphere are exactly the signed coordinate unit vectors, with negative definite Hessian (expansion near an axis has quadratic term \(-(2+\epsilon)\|z\|^2\)). They all win the drift tie, so they span. These quartic top forms are not obtained from orthogonal sums of one-variable or radial block terms: for such a sum a positive maximizing direction is confined to one block with a maximal positive scalar coefficient. A finite maximizing set spanning \(E\) requires all maximizing blocks to be one-dimensional and to span \(E\); the given axes would then force the top form to be \(\sum_i x_i^4\), excluding the cross terms.
* **Positive homogeneous inputs with one remaining direction.** If \(P=P_m\) is positive on \(S(E)\) and the dominant directions span a subspace of codimension at most one in \(E\), full unlinking also follows. In the codimension-one case, write \(Q(X)=Q((X_E\cdot v),Y)\) for a unit vector \(v\) in the remaining direction, and put \(G(s)=\mathbb E_Y[Q(s,Y)^2]\). If \(Q\) depends on \(s\), the even part of \(G\) has positive leading coefficient of positive even degree. Let \(2j\ge2\) be its least nonconstant even degree. The compact set \(K=\{z:P(z)\le1\}\) contains a ball and is symmetric because positivity forces \(m\) even. Conditioning on \(P(X_E)\le r^m\) gives \(X_E=rz\) with density proportional to \(e^{-r^2\|z\|^2/2}\) on \(K\). Odd powers of \(z\cdot v\) integrate to zero. Thus the conditional mean of \(Q^2-G(0)\), divided by \(r^{2j}\), tends as \(r\downarrow0\) to its nonzero degree-\(2j\) coefficient times the strictly positive uniform \(2j\)-th moment of \(z\cdot v\) on \(K\). But (1) first forces the conditional mean of \(Q^2\) to equal \(G(0)\) by taking \(r\downarrow0\), a contradiction. Negative definite \(P_m\) of pure homogeneous degree is treated by changing its sign.