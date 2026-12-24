# Random Steiner convergence with any bounded direction density

This extends [the exponential Steiner theorem](coupier-davydov-random-steiner-exponential-convergence.md), in the same Coupier–Davydov problem. Let \(\sigma\) be uniform probability on \(S^{d-1}\), \(d\ge2\). Suppose there are fixed \(A<\infty\) and \(p>0\) such that at every step the conditional law \(\nu\) of the direction dominates \(p\mu\) for some probability law \(\mu\le A\sigma\). The choice of \(\mu\) may vary with the entire past. Then the centered Steiner iterates satisfy both exponential estimates (1) of the companion, for every starting convex body, with constants depending on \(d,A,p,K_0\). In particular:

- There is **no** upper restriction \(A<d/(d-1)\) when the conditional densities are uniformly bounded.
- An iid direction law may be unbounded, may vanish on open sets, and may be partly singular: it suffices that its absolutely continuous component is nonzero. Indeed normalize any nonzero bounded truncation of the density and take its total mass as \(p\).
- The theorem only concerns these nondegenerate laws; qualitative rounding without any density hypothesis does not imply a uniform quantitative rate.

[Burchard–Fortier, *Random polarizations*, Adv. Math. 234 (2013), 550–573](https://arxiv.org/pdf/1104.4103#page=7), give qualitative iid Steiner convergence for reflection-generating laws (including finite support), and [Corollary 5.4 and its following discussion](https://arxiv.org/pdf/1104.4103#page=10) give a polynomial upper rate for general functions under uniform directions and ask about an exponential rate. Their [Proposition 6.2(a)](https://arxiv.org/pdf/1104.4103#page=20) gives particular functions for which random Steiner symmetrization cannot be faster than exponential. [Coupier–Davydov, Theorem 5.1 and §6](https://resolve.cambridge.org/core/services/aop-cambridge-core/content/view/EDBD3042F41BB072DC2EF468D0E4BC99/S000186780000728Xa.pdf/random-symmetrizations-of-convex-bodies.pdf#page=17) use the stricter cap for the earlier stretched-exponential estimate. Here the stronger upper estimate is for convex bodies, and rests on uniform angular coercivity for an entire class of direction laws.

## 1. Uniform reflection energy

Let \(R_u\) denote reflection in \(u^\perp\). For any finite \(A\ge1\) there is \(b=b(d,A)>0\) such that for every probability \(\mu\le A\sigma\) and every mean-zero \(g\in L^2(S^{d-1},\sigma)\),
\[
 \int\|g-g\circ R_u\|_2^2\,\mu(du)\ge b\|g\|_2^2 .                 \tag{1}
\]
Put \(T_\mu g=\int g\circ R_u\,\mu(du)\). This is a self-adjoint contraction, preserving all spherical harmonic degrees \(\mathcal H_\ell\); the left side is \(2\langle g,(I-T_\mu)g\rangle\).

If \(d=2\), write \(u=(\cos\theta,\sin\theta)\). On the span of \(e^{i\ell\phi}\) and \(e^{-i\ell\phi}\), \(\ell\ge1\), reflection exchanges these functions up to opposite phases \((-1)^\ell e^{\pm 2i\ell\theta}\). The eigenvalues of \(T_\mu\) there are therefore \(\pm|\int e^{2i\ell\theta}\,\mu(d\theta)|\). Under multiplication of the angle by \(2\ell\) modulo \(2\pi\), the resulting law is still bounded by \(A\) times uniform probability. For any phase, the largest possible expected value of its cosine is the integral with density \(A\) on the arc of length \(2\pi/A\) centered at that phase: transferring mass from smaller to larger cosine, or subtracting the threshold \(\cos(\pi/A)\), gives the inequality. The bound is \(\sin(\pi/A)/(\pi/A)<1\), uniformly in \(\ell\).

Suppose now \(d\ge3\). Take \(N=2(d-1)\) and form the real-analytic map
\[
 F:(S^{d-1})^N\longrightarrow SO(d),\qquad
 F(u_1,\ldots,u_N)=R_{u_1}\cdots R_{u_N}.
\]
It has full differential rank at the ordered tuple \((e_1,e_1,e_2,e_2,\ldots,e_{d-1},e_{d-1})\): each pair is the identity there, and varying the second normal of pair \(i\) in tangent direction \(w\perp e_i\) produces, up to sign, \(2(e_iw^t-we_i^t)\). These generate the full skew-symmetric tangent space. The determinant of \(DF\,DF^*\), using the standard analytic metrics, is analytic, nonzero at this tuple, and hence is nonzero off a null set of the connected source. Submersion charts on the full-rank set show \(F_*\sigma^N\ll m\), with density \(q\in L^1(m)\) for normalized Haar \(m\) on \(SO(d)\). In particular the product distribution \(F_*\mu^N\) has a density \(q_\mu\le A^Nq\). These product steps are only an auxiliary calculation of a power of the angular operator for a fixed law; no consecutive directions of the actual process need be independent.

On \(\mathcal H_\ell\), \(T_\mu^N\) is the integrated rotation representation with this density (with an immaterial inversion convention). The complex harmonic representation of \(SO(d)\) is irreducible, with dimension \(D_\ell=\binom{\ell+d-2}{d-2}+\binom{\ell+d-3}{d-2}\to\infty\). For any \(k\in L^2(m)\) the operator norm of its integrated action is at most \(\|k\|_2/\sqrt{D_\ell}\): for unit vectors \(a,b\), the matrix coefficient \(\langle a,\pi_\ell(G)b\rangle\) has \(L^2(m)\)-norm \(D_\ell^{-1/2}\) by Schur orthogonality. Split the common dominating density at \(q=M\), obtaining uniformly in \(\mu\)
\[
 \left\|T_\mu^N\big|_{\mathcal H_\ell}\right\|
 \ \le\ A^N\int_{\{q>M\}}q\,dm+\frac{A^N M}{\sqrt{D_\ell}}.         \tag{2}
\]
Fix \(M\) so the first term is at most \(1/4\); the right side is at most \(1/2\) for all sufficiently large \(\ell\). By self-adjointness, this bounds \(\|T_\mu|_{\mathcal H_\ell}\|\le 2^{-1/N}\) on those degrees.

For each of the finitely many remaining \(\ell\ge1\), the weakly compact class \(\{\mu:\mu\le A\sigma\}\) gives a maximum for \(\lambda_{\max}(T_\mu|_{\mathcal H_\ell})\), since the individual matrix coefficients are continuous functions of the direction. If this maximum were one, some nonzero degree-\(\ell\) harmonic \(g\) would satisfy \(g\circ R_u=g\) for \(\mu\)-almost every \(u\). For such a direction equality holds everywhere in the sphere variable, by continuity. The good normals have positive \(\sigma\)-measure. For each fixed \(x\) on the sphere the real-analytic function \(u\mapsto g(R_u x)-g(x)\) therefore vanishes identically; for complex \(g\) do this for both parts. So all reflections fix \(g\), forcing a constant, impossible for \(\ell\ge1\). This gives a uniform gap on the remaining degrees, completing (1).

## 2. Transfer to the nonlinear symmetrizations

Normalize the comparison ball to the unit ball and use \(J(K)=I(K)-I(B)\), \(I(K)=\int_K |x|^2\,dx\). The companion's uniform chord comparison (6) does not use a direction law. For \(K\) near the ball, writing \(1+f\) for its radial function and \(\delta=d_H(K,B)\), it is a lower bound for the decrease by \(c_d\) times the squared reflection difference on \(\omega\cdot u\ge\tau\), minus \(C_{d,\tau}\delta\|f\|_2^2\). By reflection this hemisphere integral is half the integral over the full nongrazing region. After averaging with respect to \(\mu\le A\sigma\), the omitted strip has cost at most \(C_d A\tau\|f-\int f\|_2^2\). Choose \(\tau\) first using (1) and then \(\delta\) sufficiently small. Since the companion proves \(J(K)\asymp\|f\|_2^2\asymp\|f-\int f\|_2^2\) there, the averaged chord decrease under \(\mu\) is at least \(c(d,A)J(K)\).

For the uniform bound away from the ball use the compact class of volume-normalized convex \(K\subset RB\) and the weakly compact class of \(\mu\le A\sigma\). The chord formula gives a continuous averaged drop. If it vanishes, almost every direction for that \(\mu\) is a reflection symmetry of \(K\); (1) on almost every radial angular indicator gives \(K=B\), as in the companion. This yields a positive uniform relative drop \(c(d,R,A)J(K)\) on the full class. Since every single symmetrization has nonnegative drop, \(\nu\ge p\mu\) preserves the bound multiplied by \(p\). Iterating the resulting conditional expectation and then using the companion's power conversion from \(J\) to \(d_H\) proves the stated mean and almost-sure bounds.

No optimal exponential constant and no claim for a purely singular law are made.