# The lower-order intersection-body iteration converges globally on star bodies

Research proof, 18 December 2026. Not externally refereed. Companion to the global convex result for the critical order.

**Theorem.** Fix \(n\ge3\) and an integer \(1\le i\le n-2\). For a star body \(K\) with positive continuous radial function (no symmetry or convexity required), iterate the lower-order intersection operator \(I_i\) of Lin–Xiong, dilating each iterate so its \((i+1)\)-st dual volume is the unit ball's. These normalized iterates converge to the unit ball in the uniform radial metric, and in each \(C^k\) radial norm after sufficiently many iterates. The conclusion also holds, with the Funk transforms taken almost everywhere, starting from any nonnegative nonzero radial function in \(L^{i+1}\). Equivalently one may use ordinary volume normalization once the iterates have bounded radial functions. The leading uniform-radial asymptotic can have a nonzero signed mode:
\[
r_j=1+\left(-\frac{i}{n-1}\right)^jY+O(\gamma^j),\qquad
\max\left\{\left(\frac{i}{n-1}\right)^2,\frac{3i}{(n-1)(n+1)}\right\}
<\gamma<\frac{i}{n-1},
\tag{1}
\]
where \(Y\) is a degree-two spherical harmonic depending on the initial datum, possibly zero. Arbitrarily small smooth perturbations have \(Y\ne0\).

**Scope and priority.** [Lin–Xiong, arXiv:2510.26381v3, Theorem 1.1](https://arxiv.org/html/2510.26381v3) classify the fixed shapes and two-cycles of exactly these operators, up to positive dilation, with the ball the only possibility. Their normalization \(1/(n-1)\) times the surface integral over the equator differs from ours by a constant, irrelevant to shape. Finite-period reduction by a nonlinear-power Lyapunov comparison is already present in the more general related program [Lin–Tang, arXiv:2611.23812v2, Theorem 1.2 and §8](https://arxiv.org/html/2611.23812v2). Their bi-dual family and its parameter pairs need not equal \(I_i^2\) at lower orders. The new point is global convergence, not another fixed-point classification; see also [Fish–Nazarov–Ryabogin–Zvavitch 2011](https://www.math.kent.edu/~ryabogin/fishball.pdf), local convergence for the classical critical operator, and [Spektor 2026](https://arxiv.org/html/2607.09412v1), local analysis of the critical order. The integer range in this companion is used in accessing Lin–Xiong's classification; no claim at nonintegral powers or critical nonconvex inputs.

## 1. Exact normalization and a monotone energy

Use probability surface measure on \(S^{n-1}\), and let \(R\) average over the probability equator. Its self-adjointness follows by exchanging the members of a Haar-distributed orthogonal pair. Set \(q=i+1\) and \(p=q/i\); after initial normalization \(\|r_0\|_q=1\), the iteration is
\[
r_{j+1}=\frac{R(r_j^i)}{a_j},\qquad a_j=\|R(r_j^i)\|_q.
\tag{2}
\]
It is precisely the stated dual-volume normalization because the \((i+1)\)-st dual volume is proportional to \(\int r^{i+1}\). After the first step the iterates are even.

In this probability convention the classical Busemann intersection inequality,
including its bounded star-set case (see [Milman–Shabelman–Yehudayoff, (1.2) and following text](https://link.springer.com/article/10.1007/s00222-025-01342-z)),
gives
\[
\|Rf\|_n\le\|f\|_{n/(n-1)}.
\]
Indeed take a radial function \(f^{1/(n-1)}\) for bounded nonnegative \(f\), use \(\rho_{IK}=\kappa_{n-1} Rf\), and then extend by positivity, bounded truncations and density. Since \(R\) is a probability operator, interpolation with its \(L^\infty\) bound gives
\[
\|Rf\|_{(n-1)b}\le \|f\|_b,\qquad n/(n-1)\le b\le\infty .
\tag{3}
\]
These transforms are consistent with the equatorial-average version for nonnegative measurable functions by monotone approximation and Fubini for orthogonal pairs. In particular \(\|R\|_{L^p\to L^q}\le1\) because \((n-1)p>q\). The denominator \(a_0>0\) as \(\int R(r_0^i)=\int r_0^i>0\).

The energy is nondecreasing. In fact \(r_{j+1}^i\) is the \(L^p\)-unit norming function for \(R(r_j^i)\), so
\[
a_j=\int R(r_j^i)\,r_{j+1}^i
=\int r_j^i R(r_{j+1}^i)\le a_{j+1}.
\tag{4}
\]
The identities extend from bounded functions by (3) and Hölder. Equality holds exactly when \(r_j^i\) is the unit norming function for \(R(r_{j+1}^i)\), equivalently \(r_{j+2}=r_j\), by strict Hölder equality. In particular all denominators stay in \([a_0,1]\). This lower bound is orbit-specific, not a uniform estimate over all starting functions.

## 2. Uniform eventual smoothing and the global limit

The improvement in (3) is genuinely stronger than preserving the normalization scale. Put \(s_k=q((n-1)/i)^k\). Iterating (3) in (2) proves
\[
\sup_{j\ge k}\|r_j\|_{s_k}<\infty
\tag{5}
\]
for every finite \(k\): use input exponent \(b=s_k/i\ge n/(n-1)\), and the common lower bound for the denominators. Thus for every finite \(s\), sufficiently late radial functions have a uniform \(L^s\) bound.

To convert these estimates to pointwise bounds, the positive kernel of \(R^2\) relative to probability spherical surface measure is
\[
c_n\bigl(1-(u\cdot w)^2\bigr)^{-1/2},\qquad c_n>0.
\tag{6}
\]
Indeed, with \(u\) fixed, first choose \(v\) uniformly in its equator and then \(w\) uniformly in the equator of \(v\). Given \(v\), the coordinate \(z=u\cdot w\) has density proportional to \((1-z^2)^{(n-4)/2}\) by the sphere coordinate formula in \(v^\perp\). By rotational symmetry about \(u\), the ratio to the full-sphere \(z\)-density \((1-z^2)^{(n-3)/2}\) is exactly the kernel. The kernel has uniformly bounded \(L^b\) norm in \(w\) for \(b<n-1\), and a uniform positive lower bound. Jensen's inequality used in the inner and outer Funk averages, respectively, gives
\[
(R^2 r_{j-2}^i)^i
   \;\le\; r_j
   \;\le\; a_0^{-(i+1)} R^2(r_{j-2}^{\,i^2}).
\tag{7}
\]
Indeed the middle function is \(\{a_{j-1}a_{j-2}^i\}^{-1}R((R(r_{j-2}^i))^i)\), and \(a_0\le a_\ell\le1\). Take a finite \(s\) large enough in (5) and use (6) with Hölder to obtain a uniform bound \(r_j\le M\) for all sufficiently late \(j\). Then \(\int r_{j-2}^i\ge M^{-1}\int r_{j-2}^{i+1}=M^{-1}\) at late indices. The lower bounds in (6)–(7) give a uniform positive lower bound as well.

Now \(R:H^s\to H^{s+(n-2)/2}\) boundedly by its classical spherical-harmonic multipliers (see, e.g., [Lin–Xiong, Lemma 2.5](https://arxiv.org/html/2510.26381v3#S2.SS1)). The standard Sobolev product estimate on the compact sphere gives
\(\|f^i\|_{H^s}\le C_{s,i}\|f\|_\infty^{i-1}\|f\|_{H^s}\) for \(s>0\), and the same estimate is elementary at \(s=0\). Thus (2), the uniform \(L^\infty\) bound and the bounded denominators successively bound \(\|r_j\|_{H^s}\) for every \(s\), uniformly over all sufficiently late \(j\) (the first eligible index is allowed to depend on \(s\)). In particular for each \(k\) the tail is precompact in \(C^k\) by Sobolev compact embedding, including when the early radial data were only measurable.

Along any convergent subsequence in \(C^0\), the limit is positive continuous and normalized, by (7). By (4) and continuity of (2), the limit has equality in (4), as \(a_j\) tends to a finite common limit. Thus its shape is a two-cycle of exactly \(I_i\) in the sense of Lin–Xiong's Theorem 1.1, and that theorem forces \(r=1\). All cluster points agree, hence the entire sequence converges in \(C^0\); precompactness in each \(C^k\) and uniqueness of its \(C^0\) limit give the stated higher-order convergence. Changing from dual-volume to ordinary volume normalization multiplies by \(\|r_j\|_n^{-1}\to1\).

## 3. Sharp leading signed degree

On even mean-zero \(C^0\) use the chart \(r=(1+f)/\|1+f\|_q\), with inverse \(f=r/\int r-1\). The one-step map of (2) is smooth and its derivative at zero is \(L=iR\). The Funk eigenvalues are those in Fish et al., §2; hence on degree two \(L\) acts by \(-\mu=-i/(n-1)\), and on even degrees at least four its absolute spectral radius is \(\nu=3i/((n-1)(n+1))\). The \(C^0\) operator-power bounds \(C\mu^j\) on mean-zero even functions and \(C\nu^j\) on the latter subspace follow from the corresponding \(L^2\) bounds followed by a fixed number of Funk powers that smooth \(L^2\) into \(C^0\), exactly as in the critical companion. Consequently \(\sup_{j\ge0}\mu^{-j}\|L^j f\|_\infty\) is an equivalent \(C^0\) norm in which \(L\) has norm at most \(\mu\). For each \(\theta\in(\mu,1)\), continuity of the derivative makes the nonlinear map a contraction with norm at most \(\theta\) in a sufficiently small neighborhood. The orbit eventually enters this neighborhood by §2. Its chart recursion is \(f_{j+1}=L f_j+O(\theta^{2j})\) in \(C^0\). For any stipulated \(\gamma\) in (1), take \(\theta^2<\gamma\). Summing the degree-two recursion after multiplication by \((-\mu)^{-j}\) gives a limiting harmonic \(Y\); the unnormalized tail is \(O(\theta^{2j})\). The complementary variation-of-constants sum is \(O(\gamma^j)\) because \(\max(\nu,\theta^2)<\gamma\). The normalization chart has quadratic error, proving (1). For initial chart \(f_0=\varepsilon Y_2\) with nonzero \(Y_2\), the contraction bound keeps the recursion errors \(O(\varepsilon^2\theta^{2j})\), and the degree-two series gives \(Y=\varepsilon Y_2+O(\varepsilon^2)\). This proves the nonzero-mode examples.
