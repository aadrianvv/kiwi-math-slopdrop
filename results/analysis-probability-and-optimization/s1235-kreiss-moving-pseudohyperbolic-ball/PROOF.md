# A uniform sublinear Kreiss dimension bound in one moving pseudohyperbolic ball

Draft, 17 Dec 2026. Finite-dimensional complex Hilbert/operator norm. The proof passed an independent hostile review; literature screening is preliminary.

**Theorem.** For every \(K\ge1\) there is \(\eta_K>0\) such that, for every fixed \(0\le r<1\), there is \(C_{K,r}<\infty\) with the following property. If \(T\) is a complex \(d\)-dimensional Hilbert space operator,
\[
K(T)=\sup_{|\lambda|>1}(|\lambda|-1)\|(\lambda I-T)^{-1}\|\le K,\qquad
\sigma(T)\subset\{z: |(z-a)/(1-\bar a z)|\le r\},
\]
for some \(a\in\mathbb D\), then
\[
\sup_{k\ge0}\|T^k\|\le C_{K,r}d^{1-\eta_K}.
\]
There is no lower bound on \(1-|a|\), and no diagonalizability or bound on Jordan multiplicity. One can replace \(d\) by the degree of the minimal polynomial, using it in section 2. In particular all singleton spectra, even with their eigenvalue arbitrarily close to the unit circle, satisfy this estimate uniformly; a singleton on the unit circle itself is \(T=aI\), since a nontrivial Jordan block would violate Kreiss. This establishes a structural part of the 2013 Nikolski dimension question, not the general case.

## 1. Operator short windows

The disc form of the Kreiss inequality is
\[
\|(I-zS)^{-1}\|\le K_S/(1-|z|)\quad(|z|<1).
\tag{1}
\]
For \(S\) satisfying (1), and finite integer intervals \(I,J\) contained in an interval of at most \(2M+2\) integers, use the convolution matrix with entries \(S^{j-i}\) for \(j\ge i\), zero otherwise. Its \(\ell^2(I;H)\to\ell^2(J;H)\) norm is at most \(C_0 K_S M\) for \(M\ge1\), where \(C_0\) is absolute. Indeed, damp by \(\rho^{j-i}\), \(\rho=e^{-1/M}\); the full \(\ell^2(\mathbb Z;H)\) convolution has norm at most \(K_S/(1-\rho)\) by its multiplier \((I-\rho e^{i\theta}S)^{-1}\) and Plancherel. The series converges in norm by the spectral radius formula. Restrict its rows and columns, and conjugate by diagonal powers relative to the first index. The product of these diagonal norms is at most \(e^4\), and \((1-\rho)^{-1}\le2M\).

For consecutive adjacent orbital blocks \(E,F\), both of length \(u\), with \(v_{j+1}=Sv_j\) throughout, applying the preceding convolution from \(E\) to \(F\) to inputs \(v_i\) gives outputs \(u v_j\). Hence
\[
\|v\|_{\ell^2(F)}\le D\|v\|_{\ell^2(E)},\qquad
\|v\|_{\ell^2(F)}\le q\|v\|_{\ell^2(E\cup F)},\qquad
D=C_0 K_S,\quad q=D/\sqrt{1+D^2}<1.
\tag{2}
\]
Consequently the restriction to the last \(u\) terms of an orbit of length \(2^h u\) loses the factor \(q^h=(u/(2^h u))^\delta\), where \(\delta=-\log_2 q\in(0,1)\) after increasing \(C_0\) if necessary.

Let \(A_{M,u}=(S^{M+i-j})_{0\le i,j<u}\), with \(1\le u\le M/8\) and integer center \(M\). Interpret this as convolution from \(I=[0,u)\) to the last \(u\) sites of \(J'=[M+u-2^h u,M+u)\), where \(2^h u\le M/2<2^{h+1}u\). All input sites precede \(J'\). The outputs on \(J'\) are a single orbit; taking their endpoint block and using (2) gives
\[
\|A_{M,u}\|\le C_{K_S} M (u/M)^\delta.
\tag{3}
\]
Pair input and output time vectors with equal moduli \(u^{-1/2}\) and individually chosen unimodular phases. For \(|\zeta|=1\) this gives
\[
\left\|\sum_k (1-|k-M|/u)_+\zeta^k S^k\right\|\le\|A_{M,u}\|,
\tag{4}
\]
by counting the \(u-|k-M|\) pairs \(i,j\) of each lag \(M+i-j=k\); overall scalar \(\zeta^M\) changes no norm. All lags here are nonnegative.

Fix a smooth bump \(\psi\), equal to 1 on \([-1,1]\), supported in \([-2,2]\). Use \(u=4m\) in (4), for integers \(1\le m\le M/32\). Remove its tent by the scalar multiplier \(g(k/m-M/m)\) with \(g(x)=\psi(x)/(1-|x|/4)\) on \([-2,2]\), zero outside. This multiplier is represented on \(\zeta\) by convolution with a scalar trigonometric kernel of uniformly bounded \(L^1\) norm. Here is a useful elementary uniform criterion: if a continuous, compactly supported scalar \(g\) has derivative of bounded variation (piecewise smooth suffices), then \(\widehat g(\xi)=O((1+|\xi|)^{-2})\); Poisson summation (or Fourier periodization followed by coefficient integration) bounds the normalized \(L^1\) norm of \(\sum_{\ell\in\mathbb Z}g(\ell/m)e^{i\ell\theta}\) by a constant times \(\|\widehat g\|_1\), independent of \(m\ge1\). Translation by integer \(M\) only modulates it. We have obtained
\[
\sup_\zeta\left\|\sum_{k\ge0}\psi((k-M)/m)\zeta^kS^k\right\|
\le C_{K_S,\psi} M (m/M)^\delta\quad(m\le M/32).
\tag{5}
\]
For all integer \(M\ge0\), without that restriction, the same smooth sum is bounded by \(C_\psi K_S(M+m+1)\). To see this, integrate the resolvent at \(\rho=e^{-1/(M+m+1)}\) against the multiplier sequence \(\psi((k-M)/m)\rho^{-k}\) on all \(k\in\mathbb Z\). After writing \(k=M+mx\), the compactly supported function and each of its fixed-order derivatives are uniformly bounded, since \(M/(M+m+1)\le1\) and \(m/(M+m+1)\le1\). Use (1) and the same periodization criterion. The use of all integers for this scalar kernel does not create negative powers of \(S\).

## 2. Moving the spectrum and truncating only the centered variable

Rotate to \(a\in[0,1)\) and let \(S=(T-aI)(I-aT)^{-1}\), so \(\sigma(S)\subset r\overline{\mathbb D}\) and \(T=b_a(S)\) for \(b_a(z)=(a+z)/(1+az)\). The transformed Kreiss constant \(K_S\le C K^2\) uniformly in \(a\). Indeed, \(\|T\|\le4K\) by the \(|z|=1/2\) coefficient estimate in (1). For \(|z|<1\), set \(c=(a+z)/(1+az)\); then
\[
(I-zS)^{-1}=(I-aT)(I-cT)^{-1}/(1+az).
\]
If \(|c|\le1/2\), use (1) for \(T\), \(\|I-aT\|\le1+4K\), and \((1-|z|)/|1+az|\le1\). Otherwise expand \((I-aT)(I-cT)^{-1}=(a/c)I+(1-a/c)(I-cT)^{-1}\). The first term contributes at most 2 to the normalized estimate, while the second contributes at most
\[
K\frac{|z|}{|c|}\frac{1+|c|}{1+|z|}\le4K,
\]
by \(1-|c|^2=(1-a^2)(1-|z|^2)/|1+az|^2\).

Let \(d\) be the dimension or the degree of the minimal polynomial of \(S\). Its monic polynomial \(p\) of degree \(d\) annihilates \(S\) and has its roots in \(r\overline{\mathbb D}\). The operator polynomial \(p(w)(wI-S)^{-1}\) has degree at most \(d-1\) (use the difference quotient of \(p(w)-p(S)\)). On \(|w|=2\) its norm is at most \(K_S(2+r)^d\), by Kreiss. With \(\tau=(1+r)/2\), maximum modulus and \(|p(w)|\ge(\tau-r)^d\) on \(|w|=\tau\) give
\[
\|S^j\|\le K_S C_r^d\tau^{j+1},\qquad j\ge0.
\tag{6}
\]
Take integer \(L=\lceil A_r d\rceil\) with \(A_r\) large enough to have \(\sum_{j\ge L}\|S^j\|\le C_{K_S,r}e^{-2L/A_r}\), say. The resolvent on the *unit circle* has the auxiliary bound
\[
\sup_{|z|=1}\|(I-zS)^{-1}\|\le C_{K_S,r} L.
\tag{7}
\]
For the polynomial truncation \(\sum_{j<L}z^j S^j\), evaluate first at \(|z|=\exp(-1/L)\); (1) and (6) give \(O_{K_S,r}(L)\). Increasing to \(|z|=1\) multiplies the sup by at most \(e\): apply maximum modulus to the reversed polynomial on the disc. Add the negligible tail on \(|z|=1\) from (6). In particular \(\sup_{j\ge0}\|S^j\|\le C_{K_S,r} L\) by integration. This step does not bound the time of the peak for \(T\) itself.

## 3. Uniform wave packets for the Möbius powers

For \(n\ge1\) set \(f(e^{i\theta})=b_a(e^{i\theta})^n\). It has modulus 1 and a smooth local argument \(G\) with
\[
G'(\theta)=n(1-a^2)/|1+a e^{i\theta}|^2\ge0,\qquad
 |(G')^{(j)}(\theta)|\le C_j G'(\theta)|1+a e^{i\theta}|^{-j}.
\tag{8}
\]
The bounds follow by differentiating the two linear factors of the denominator, since derivatives of \(1+a e^{\pm i\theta}\) of positive order have modulus at most 1, and \(|1+a e^{i\theta}|\le2\). For any smooth \(g\) on the circle write
\[
\mathcal F_S(g)=\sum_{k\ge0}\widehat g(k)S^k
              =\int g(e^{i\theta})(I-e^{-i\theta}S)^{-1}\,\frac{d\theta}{2\pi}.
\tag{9}
\]
Both converge by (6); for \(g=f\) the value is \(T^n\) by analytic functional calculus.

For large \(L\) put \(a_0=L^{-1/16}\), \(h=L^{-5/8}\), \(m=\lceil L^{3/4}\rceil\), \(M_* = L^{7/8}\). Remove the arc \(|\theta-\pi|\le2a_0\) with a smooth cutoff equal to 1 on \(|\theta-\pi|\le a_0\) (circular distance). By (7), the removed piece in (9) is bounded by \(C_{K_S,r} L a_0\). On the remainder use a smooth partition of unity into \(O(h^{-1})\) arcs of length \(C h\), with scaled derivatives uniformly bounded. Multiplying by the complement of the removed cutoff respects these bounds, because \(h/a_0\le1\); discard any packet identically zero. Write \(g_\nu(\theta)=\alpha_\nu(\theta)e^{iG(\theta)}\) for a remaining packet, center \(\theta_\nu\) at distance \(\ge a_0/2\) from \(\pi\). On its whole containing arc \(|1+a e^{i\theta}|\gtrsim a_0\) uniformly in \(a\): if \(a<1/2\) use \(1-a\), otherwise use the sine of half the circular distance. Values of \(G'\) are comparable, with ratio tending uniformly to 1 on the arc, by the logarithmic derivative in (8) and \(h/a_0=o(1)\). Let \(M\) be the nearest nonnegative integer to \(G'(\theta_\nu)\), with either choice on ties.

**Near packets, \(M\le4L\).** With \(\theta=\theta_\nu+hu\), the function \(\alpha_\nu(\theta)e^{i(G(\theta)-M\theta)}\) has bounded derivatives of each fixed order in \(u\), uniformly in \(a,n,L,\nu\). For the first derivative of the phase, use \(h|G'-M|\lesssim h+h^2L/a_0=O(1)\). For orders \(j\ge2\) use \(h^jL/a_0^{j-1}=O_j(1)\). The packet support in \(u\) has bounded length. Thus
\[
|\widehat g_\nu(k)|\le C_B h(1+h|k-M|)^{-B},\qquad B\ge2.
\tag{10}
\]
Insert the cutoff \(\psi((k-M)/m)\) in (9). The norm error per packet is at most \(C_{B,K_S,r}L(1+hm)^{1-B}\), using (10), summation, and \(\sup_k\|S^k\|=O(L)\). The total error over all packets is \(o(1)\), for instance with \(B=40\), since \(hm\asymp L^{1/8}\).

For the retained part use the original \(g_\nu\) as test function against the cutoff operator kernel on the unit circle. Its \(L^1\) norm is at most \(C h\). If \(M<M_*\), the coarse window bound at the end of section 1 gives \(C K_S(M+m+1)\lesssim K_S L^{7/8}\). If \(M_*\le M\le4L\), then \(m\le M/32\) for all sufficiently large \(L\), and (5) gives at most \(C_{K_S} L^{1-\delta/8}\), using \(m/M=O(L^{-1/8})\). Sum the resulting \(C h\) factors over \(O(h^{-1})\) packets.

**Far packets, \(M>4L\).** For \(0\le k<L\), the phase \(\theta\mapsto G(\theta)-k\theta\) has derivative of magnitude at least \(c M\) throughout each packet. In the scaled variable \(u\), higher derivatives divided by \(hM\) are bounded uniformly by (8), since \(h/a_0\le1\); the first derivative divided by \(hM\) stays bounded away from 0. Integrating by parts \(B\) times in \(u\), with the compactly supported bump, yields
\[
|\widehat g_\nu(k)|\le C_B h(hM)^{-B}\quad(0\le k<L).
\]
With \(\|S^k\|\ll L\), the low-\(k\) contribution across all far packets is \(\ll L^2(hL)^{-B}=o(1)\). For \(k\ge L\), use \(|\widehat g_\nu(k)|\lesssim h\) and the exponential tail (6). This treats arbitrarily large \(n\) and \(a\uparrow1\) without a time cutoff in \(n\).

Adding the bad arc, near packets, and far packets gives
\[
\sup_n\|T^n\|\lesssim_{K,r} L^{1-\min(1/16,\delta/8)},
\]
where \(\delta\) is chosen uniformly using the upper bound \(K_S\le CK^2\) in (2). The finitely many smaller \(L\) can be absorbed in the constant using (7) and (9) directly, and \(n=0\) is trivial. Möbius substitution is rational with analytic inverse on the appropriate spectra, so the two minimal-polynomial degrees are equal (Jordan block sizes preserve because the derivative is nonzero). This proves the theorem.

## 4. Prior, significance, and limitations

- [Nikolski, 2013/2014, Sublinear dimension growth in the Kreiss Matrix Theorem](https://doi.org/10.1090/S1061-0022-2014-01295-2) asks for sublinear dependence on dimension as \(K\) stays fixed. His main family is diagonalizable with unimodular eigenvalues and employs geometric eigenbasis data, not a Frobenius or entrywise norm. The current result has interior spectra in one fixed-radius hyperbolic ball; their centers are unbounded in hyperbolic distance from 0. Do not equate any fixed \(r\) with all matrices or with a uniform assertion for \(r\uparrow1\).
- [Arnold, 2608.13397v4, Theorem 1.3](https://arxiv.org/abs/2608.13397) gives polynomial gap in *time* for arbitrary complex Hilbert operators and is credited for the underlying dyadic orbit mechanism in section 1. Its discrete bound immediately handles matrices with uniformly strictly interior radius by combining with (6), and nilpotents since powers terminate. It does not by itself control a moving singleton whose peak time can escape every \(O(d)\) window. Section 1's shifted short-width multiplier and sections 2–3's chirp use are the key new steps. The recent [Majdak–Suciu 2612.23768](https://arxiv.org/abs/2612.23768) independently applies closely related dyadic endpoint block estimates to unweighted/rotated Cesàro boundedness; credit that overlap, no independent novelty is asserted for the rectangular estimate by itself.
- [Szehr–Zarouf, On the condition number of a Kreiss matrix](https://doi.org/10.4153/S0008439523000437) is close in the exact singleton spectral family, but concerns \(\|T^{-1}\|\|T\|\) rather than the positive-power maximum. [Szehr–Zarouf, l_p-norms of Fourier coefficients of powers of a Blaschke factor](https://arxiv.org/abs/1701.02358) studies scalar coefficient magnitudes and is close in the choice of oscillatory function; no scalar coefficient asymptotic is needed here. A targeted search for the specific moving-ball dimension result, singleton Kreiss power estimate, and Möbius powers of nilpotents did not expose a matching theorem; priority remains provisional.
- The affine change \((T-aI)/(1-a)\) cannot substitute for Möbius: if \(U_d\) is the standard nilpotent shift and \(T=b_a(U_d)\), then \(T\) is a contraction (so \(K(T)=1\)), but \((T-aI)/(1-a)=(1+a)U_d(I+aU_d)^{-1}\) has first column norm \((1+a)(\sum_{\ell=0}^{d-2}a^{2\ell})^{1/2}\to2\sqrt{d-1}\) as \(a\uparrow1\). Thus the affine transform has unbounded Kreiss constant by \(\|A\|\le4K(A)\), even for singleton spectra. The moving-ball proof removes this genuine barrier with the disc automorphism plus its frequency localization.
- The general conjecture is not reached. Splitting arbitrarily many spectral clusters using Riesz projections can lose a full factor depending on their nonorthogonality; no uniform cluster assembly estimate is claimed.
