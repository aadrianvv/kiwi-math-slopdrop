# The eighth Busemann–Petty problem in sufficiently large dimension

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r462.md). This is not peer review or formal verification.

Proposed proof, pending independent review.

## 1. Statement and dependencies

**Theorem.** There is an absolute \(n_0\) such that, if \(n\ge n_0\), an origin-symmetric convex body \(K\subset\mathbb R^n\) satisfies
\[
       dS_K=c\,A_K^{n+1}\,d\omega,\qquad c>0,\qquad
       A_K(u)=|K\cap u^\perp|_{n-1},
 \tag{1}
\]
if and only if it is an ellipsoid. Here \(S_K\) is the ordinary surface area measure, \(\omega\) ordinary spherical area, and (1) is equality of measures, excluding additional singular parts.

This is [Busemann–Petty (1956), Problem 8](https://doi.org/10.7146/math.scand.a-10457) in the formulation of [Alfonseca–Nazarov–Ryabogin–Yaskin, pp. 1–3](https://arxiv.org/pdf/2101.08384). For a smooth body of positive curvature (1) prescribes the Gauss curvature at normal \(u\) proportional to \(A_K(u)^{-n-1}\). Those authors prove rigidity near ellipsoids in each fixed dimension. We assume neither proximity nor regularity nor any further symmetry. Our result does not give all \(n\ge3\), nor do we use a fixed-dimensional local theorem with unspecified thresholds.

This proof relies on three other proposed proofs:

* [H: Problem 5 in large dimension](FIFTH.md), §§4, 8, for two equatorial averaging estimates;
* [G: the full section moment](SECTION-ESTIMATES.md), (2)–(3), including its dependence on H, for the integrated and signed kernel estimates;
* [T: stability of the symmetrized Gaussian transport inequality](ENTROPY-SUPPORT.md), Corollary (2), for an entropy stability bound for Blaschke–Santaló.

The first step is a monotonicity of the volume product along the intersection-body map **at a solution**. The second uses the stability estimate to return from information about the intersection body to the angular law of the original body. We will use entropy, not just its consequence in total variation, to handle the final regime where tiny exceptional sets can still have large radii.

For \(T_0\in GL(n)\), put \(v=T_0^{-\mathsf T}u/|T_0^{-\mathsf T}u|\) and \(a=|\det T_0|\). The section area in direction \(v\) after transformation is \(a|T_0^{-\mathsf T}u| A_K(u)\). The transformed surface measure is the pushforward of \(a|T_0^{-\mathsf T}u|\,dS_K(u)\) by the same normal transformation, whose spherical Jacobian is \(a^{-1}|T_0^{-\mathsf T}u|^{-n}\). Thus (1) is preserved with a changed constant. This proves the converse from the ball, and allows us to put \(K\) in isotropic position, meaning that \(X\) uniform on \(K\) has covariance \(I_n\).

## 2. The volume product and entropy

Write \(\sigma=\omega/(n\kappa_n)\) for spherical probability, \(\kappa_n\) for unit-ball volume, \(p=A_K/|K|\), \(\bar p=\int p\,d\sigma\), and
\[
         J=IK/|K|,\qquad \epsilon=\|\Delta p\|_{L^2(\sigma)}.
\]
By Busemann's theorem \(J\) is convex, with radial function \(p\), so \(h_{J^\circ}=1/p\). Rewrite (1) as \(dS_K=b\,p^{n+1}\,d\omega\). Then
\[
               |K|\,|K^\circ|\ \ge\ |J|\,|J^\circ|.
 \tag{2}
\]
Indeed, Minkowski's first inequality gives
\[
 b|J|=\frac1n\int h_{J^\circ}\,dS_K
           \ \ge\ |K|^{(n-1)/n}|J^\circ|^{1/n}.
\]
On the other hand, Hölder applied to
\(p^n=(h_K p^{n+1})^{n/(n+1)}(h_K^{-n})^{1/(n+1)}\) gives
\[
 |J|=\frac1n\int p^n\,d\omega
       \le (|K|/b)^{n/(n+1)} |K^\circ|^{1/(n+1)}.
\]
Raising the two inequalities to \(n\) and \(n+1\) respectively and eliminating \(b\) proves (2).

Define
\[
       f=\frac{\rho_K^n}{\int\rho_K^n\,d\sigma},\quad
       H_f=\int f\log f\,d\sigma
                   =\int (f\log f-f+1)\,d\sigma,\quad
       t=\frac12\int|f-1|\,d\sigma.
\]
Polar integration gives \(f\) as the density of \(X/|X|\); \(t\) also equals total variation between the uniform probability measures on \(K\) and its equal-volume centered ball. By Pinsker's inequality, T (2), (2) above and G (2),
\[
 2t^2\le H_f\le C\log(en)\log\frac{\kappa_n^2}{|K|\,|K^\circ|}
      \le C\log(en)\,\epsilon^2,\qquad
 \epsilon\le C n^{-1/32}\sqrt{\log(en)} .
 \tag{3}
\]
In particular \(t=o(1)\) along any sequence of solutions. If \(t\ge e^{-n^{1/100}}\) on a subsequence, G (3) gives there
\[
                \epsilon\le C t\,n^{-1/2}(C n^{1/50})^5
                        =O(t n^{-2/5}),
\]
contradicting (3). We are left with \(0<t<e^{-n^{1/100}}\) or the ball.

## 3. Entropy contraction at very small distance

The isotropic radius and volume bounds in G §2 imply \(0\le f\le M=(Cn)^n\). Consequently
\[
                    H_f\le C n\log(en)\,t ,
 \tag{4}
\]
since \(x\log x-x+1\le \max(1,\log M)|x-1|\) for \(x\in[0,M]\). In the regime left to exclude, \(0<H_f\le e^{-n^{1/100}/2}\) for all sufficiently large \(n\).

Put \(\alpha=(n-1)/n\), \(\beta=(n+2)/n\). Write \(R\) for equatorial probability averaging and \(\Pi_2\) for orthogonal projection onto degree-two spherical harmonics. Polar integration in hyperplanes, and polar integration of the second moments in \(K\), give respectively
\[
          \frac p{\bar p}=\frac{R f^\alpha}{\int f^\alpha\,d\sigma},
             \qquad \Pi_2(f^\beta)=0.
 \tag{5}
\]
For the second identity test against \(u^\mathsf T A u\), \(A\) symmetric trace-free. Also \(\int f^\alpha\,d\sigma\ge\int\min(f,1)\,d\sigma=1-t\), and \(c_1\le p\le C_1\) by isotropy and log-concavity of the marginals.

Split
\[
       F_0=(f^\alpha-1)\mathbf1_{\{f\le2\}},\qquad
       F_1=(f^\alpha-1)\mathbf1_{\{f>2\}} .
\]
We claim
\[
   \|\Delta R F_0\|_2\le C(n^{-1}\sqrt{H_f}+n^3H_f),
      \qquad
   \|\Delta R F_1\|_2\le C n^{21}H_f^{\,1-20/n}.
 \tag{6}
\]
All function norms here use spherical probability.

On \([0,2]\) the entropy integrand dominates \(c_2(x-1)^2\), and there
\[
  |x^\alpha-1|\le C|x-1|,\qquad
  \left|x^\alpha-1-\frac{\alpha}{\beta}(x^\beta-1)\right|
                       \le \frac Cn |x-1|.
\]
For the second bound use the mean value theorem in the exponent and the uniform bound \(|x^a\log x|\le C|x-1|\) for \(1/2\le a\le 2\), extending at 0. Thus \(\|F_0\|_2\le C\sqrt{H_f}\). On \(x>2\) the entropy integrand dominates \(c_3 x\); hence
\[
    \int_{\{f>2\}}|f^\beta-1|\,d\sigma
                   \le C M^{2/n} H_f\le C n^2 H_f .
\]
The norm \(\|\Pi_2\|_{1\to 2}\) is at most the square root of the degree-two dimension, hence \(O(n)\): the projection kernel has constant diagonal by rotations and its trace is the dimension. By (5) these bounds imply
\[
          \|\Pi_2 F_0\|_2\le C n^{-1}\sqrt{H_f}+C n^3 H_f .
\]
On degree 2 the multiplier of \(\Delta R\) is bounded, on constants it vanishes, and on even degrees \(\ell\ge4\) it is at most \(C/n\) in absolute value by H §8. This proves the first estimate in (6).

For the second, \(\|F_1\|_1\le C H_f\), \(\|F_1\|_\infty\le M\). The quadratic form for \(\|\Delta R F_1\|_2^2\) in H §4 has a kernel of absolute value at most
\(C n^2(1-\langle u,v\rangle^2)^{-9/2}\). For \(q=n/20\) the factor after \(C n^2\) has \(L^q(\sigma\otimes\sigma)\) norm at most \(C\), since the scalar product density is proportional to \((1-z^2)^{(n-3)/2}\) with constant \(O(\sqrt n)\), and subtracting \(9q/2\) from that exponent leaves at least \(n/5\) for large \(n\). Hölder and interpolation, \(1/q+1/q'=1\), give
\[
       \|\Delta R F_1\|_2\le C n\|F_1\|_{q'}
                 \le C n M^{20/n}(C H_f)^{1-20/n},
\]
as desired. This argument allows radii that are not uniformly close to the ball on the exceptional set.

Since \(f^\alpha=1+F_0+F_1\), equations (5)–(6) yield
\[
             \epsilon\le C\big(n^{-1}\sqrt{H_f}
                         +n^{21}H_f^{1-20/n}\big).
\]
For \(0<H_f\le e^{-n^{1/100}/2}\) this implies \(\log(en)\epsilon^2=o(H_f)\), contradicting (3). Therefore no sequence of nonballs in isotropic position can satisfy (1) in dimensions tending to infinity. Equality \(t=0\) means equality with the ball as convex bodies, completing the proof.
