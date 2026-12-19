# Finite harmonic defects and sharp stability for mean projections

For integers \(d\ge3\) and \(2\le k\le d-1\), let \(P_kK\) be the Minkowski average of the orthogonal projections of a compact convex set \(K\subset\mathbb R^d\) onto uniformly distributed \(k\)-planes, regarded as subsets of \(\mathbb R^d\). There is a finite, effectively computable set of degrees \(\mathcal E_{d,k}\) such that two sets have the same \(P_k\) data exactly when their support-function difference lies in \(\bigoplus_{n\in\mathcal E_{d,k}}\mathcal H_n\). In particular, despite the possible kernel, **every polytope is uniquely determined by its \(P_k\) data among all compact convex sets**, for every \(d,k\) in this range. The same holds for any support function whose spherical mean radius measure \((\Delta_{S^{d-1}}+(d-1))h_K\) is singular with respect to spherical area.

On a fixed bounded class the inverse, modulo this precise finite kernel, obeys the optimal \(L^2\) Hölder estimate with exponent \(3/(3+2(d-k))\), without an arbitrarily small exponent loss. The estimate and the exponent sharpen further in the exceptional parity when \(d>4k\). The unresolved arithmetic question whether \(\mathcal E_{d,k}\) is empty for all the remaining pairs is not claimed.

**Original scope and priority.** [Goodey–Kiderlen–Weil, Example 3](https://pure.au.dk/ws/files/34827990/imf_thiele_2007_11.pdf#page=7) record injectivity for \(k\ge d/2\), \(k=3\), and \(k=2\) except \(d=14\), and leave \(3<k<d/2\) open. Their Theorem 8.1(b) gives the underlying integral/finite expression for the multipliers. [Kiderlen, §1.1(d), Eq. (15)](https://pure.au.dk/ws/files/34828043/imf_thiele_2007_04.pdf#page=13) explicitly expects the exponent \(3/(3+2(d-k))-\gamma\) for unrestricted support functions whenever the pair is not exceptional; the [published article](https://doi.org/10.1512/iumj.2008.57.3348) is from 2008. The earlier [Goodey–Jiang–Kiderlen](https://doi.org/10.1112/S0024610704005551) work treats the parity-matched centrally symmetric/equal-width cases, joint data of two \(k\)'s, and rules out nontrivial polytopes in the **range** of the map (a different statement about output, not the input uniqueness here). The results below add the pole/cusp asymptotics in every parity, an effective finite defect, the exact unrestricted inverse exponent modulo that defect, its sharpness, and single-input rigidity for singular curvature measure. The \(k=1\) operator has an infinite odd-harmonic defect and is not included.

## 1. Exact harmonic orders

Write \(T_{d,k}h=h_{P_kK}\) when \(h=h_K\). If \(t=\|\pi_L u\|\) for a random \(k\)-plane \(L\) and fixed unit \(u\), then \(t^2\) has beta law with parameters \(k/2,(d-k)/2\); the conditional direction \(\pi_Lu/t\) is uniform on the sphere section with inner product \(t\) with \(u\). This follows by the normalized Gaussian representation of a random unit vector. Since \(h_K(\pi_Lu)=t h_K(\pi_Lu/t)\), its multiplier on \(\mathcal H_n\) is
\[
 m_n=C_{d,k}\int_{-1}^1 P_n(t)(1-t^2)^\alpha t_+^k(1-t^2)^{-b}\,dt,\quad
 C_{d,k}=\frac2{B(k/2,(d-k)/2)},\quad
 \alpha=(d-3)/2,\quad b=(k-1)/2 .
 \tag{1}
\]
Here \(P_n=P_n^{(\alpha,\alpha)}/P_n^{(\alpha,\alpha)}(1)\) denotes the normalized zonal polynomial, \(P_n(1)=1\) and \(|P_n|\le1\) by the addition theorem. The notation \(t_+^k\) means zero on \(t<0\).

Two explicit models suffice. The model at \(t=1\), for \(\gamma<\alpha+1\), has coefficient
\[
 I_n(\gamma)=\int_{-1}^1(1-t)^{-\gamma}P_n(t)(1-t^2)^\alpha\,dt
 =\frac{2^{2\alpha-\gamma+1}\Gamma(\alpha+1)\Gamma(\alpha-\gamma+1)(\gamma)_n}
 {\Gamma(n+2\alpha-\gamma+2)}.
 \tag{2}
\]
The interface model at \(t=0\), for \(s>-1\), gives
\[
 J_n(s)=\int_0^1t^s P_n(t)(1-t^2)^\alpha\,dt
 =\frac{2^{-s-1}\sqrt\pi\,\Gamma(\alpha+1)\Gamma(s+1)}
 {\Gamma((s-n+2)/2)\Gamma((s+n+d)/2)}.
 \tag{3}
\]
For (2), normalized Rodrigues has prefactor \((-1)^n\Gamma(\alpha+1)/(2^n\Gamma(n+\alpha+1))\) in front of \(D^n(1-t^2)^{n+\alpha}\). Integration by parts differentiates the model \(n\) times, leaving a beta integral. For (3), first work at \(s>n-1\) and integrate by parts identically; the remaining beta integral and gamma duplication give (3), then continue analytically in \(s\) to \(s>-1\). These identities also cover polynomial models, including any vanished coefficient. By gamma reflection, for integer \(s\ge0\), \(n>s\),
\[
 J_n(s)=
 \frac{2^{-s-1}\Gamma(\alpha+1)\Gamma(s+1)}{\sqrt\pi}
 \sin\frac{\pi(n-s)}2\,
 \frac{\Gamma((n-s)/2)}{\Gamma((n+s+d)/2)} .
 \tag{4}
\]

To justify the separation to any fixed polynomial accuracy, subtract from the kernel in (1) finitely many global models \((1-t)^{-b+j}\) with the Taylor coefficients of \((1-v)^k(2-v)^{-b}\) at \(v=1-t=0\). Also subtract finitely many global models \(t_+^{k+2j}\) with coefficients of \((1-t^2)^{-b}\) at zero. Each family is smooth near the other family's singular point, and the original kernel and both families are smooth at \(-1\). Taking enough terms makes the remainder \(g\) in \(C^{2H}[-1,1]\) for any prescribed integer \(H\). For \(n\ge1\), self-adjointness of \(\mathscr D=(1-t^2)D^2-(d-1)tD\) in \(L^2((1-t^2)^\alpha\,dt)\) and \(\mathscr D P_n=-n(n+d-2)P_n\) bound the remaining integral by
\[
 [n(n+d-2)]^{-H}\int_{-1}^1|\mathscr D^H g(t)|(1-t^2)^\alpha\,dt.
 \tag{5}
\]
Boundary terms vanish because the differentiated divergence weight \((1-t^2)^{\alpha+1}\) in each integration tends to zero and the undivided functions at that step have bounded derivatives.

Define the positive constants
\[
 A=2^{d-k-1}\frac{\Gamma((d-1)/2)\Gamma((d-k)/2)}{\Gamma((k-1)/2)},\qquad
 B=2^{d/2-1}\frac{\Gamma((d-1)/2)\Gamma(k+1)}{\sqrt\pi}.
\]
The leading pole model is \(2^{-b}I_n(b)\) and the leading interface model is \(J_n(k)\). In the parity \(n\equiv k\pmod2\), all the finitely many interface models are exactly zero for large \(n\), and (2)–(5) give
\[
 C_{d,k}^{-1}m_n=A n^{-(d-k)}(1+O(n^{-1})).
 \tag{6}
\]
In the opposite parity both occur:
\[
 C_{d,k}^{-1}m_n=
 A n^{-(d-k)}(1+O(n^{-1}))
 + B\sin\frac{\pi(n-k)}2\, n^{-(k+d/2)}(1+O(n^{-1})).
 \tag{7}
\]
The higher terms of each model family lower its order by at least two powers; take \(2H>\max(d-k,k+d/2)+2\) in (5). The gamma-ratio expansion of each leading model incurs only the displayed \(O(n^{-1})\) relative error. At the possible transition \(d=4k\) the terms cannot cancel: writing \(r_k=B/A=2^{-k}\Gamma(k+1)\Gamma((k-1)/2)/(\sqrt\pi\Gamma(3k/2))\), one has \(r_2=1/4\), \(r_3=4/(35\pi)\), and
\[
 \frac{r_{k+2}}{r_k}=\frac{(k-1)(k+1)(k+2)}{(3k)(3k+2)(3k+4)}<1 .
\]
Thus all sufficiently high \(m_n\) are nonzero. Their sign is eventually positive in both parities for \(d\le4k\), whereas for \(d>4k\) the unmatched parity eventually alternates as \(\sin(\pi(n-k)/2)\).

This is effective for every fixed \(d,k\), not only qualitative. For clarity, (2) and (4) have integer or half-integer gamma shifts. Bounds on their ratios with explicit relative \(O(n^{-1})\) constants follow from finite products and
\(x/\sqrt{x+1/2}\le\Gamma(x+1/2)/\Gamma(x)\le\sqrt x\) for \(x>0\), which is gamma log-convexity. One can bound (5) by a computable constant without any oscillatory integration: on \(0\le t\le1/2\) use the zero-interface Taylor remainder on the analytic disk \(|t|<3/4\), on \(1/2\le t\le1\) use the pole Taylor remainder in \(|v|<1\). Both analytic factors have explicit elementary bounds on those fixed disks; Taylor coefficients and differentiated tails are bounded by Cauchy's inequality and geometric series. On \([-1,0]\) only the pole models need bounding, with \(1-t\ge1\). Thus a finite certified cutoff follows by comparing the leading powers and remainder bounds, using \(B/A\le1/4\) on the transition. Below this cutoff, zeros are checked exactly with rational arithmetic: factor out the first nonzero beta moment in the parity of \(n\), then each consecutive even-step moment ratio in (1) is \((k+p+1+2j)/(d+p+1+2j)\) for \(p=n\bmod2\); the coefficients of the normalized Gegenbauer polynomials are rational. No finite empirical search is used in the theorem.

## 2. Rigidity at singular mean radius

The degree-zero multiplier is positive and the degree-one multiplier is \(k/d>0\), since the mean of the random orthogonal projection matrix is \((k/d)I\). By (6)–(7) the kernel is the finite sum of its zero harmonic spaces. Hence equality \(P_kK=P_kL\) forces \(\phi=h_L-h_K\) to be smooth and of mean zero. Put \(S(h)=\Delta_{S^{d-1}}h+(d-1)h\); for a support function this is the nonnegative trace of the matrix radius measure, because the homogeneous extension of \(h\) is convex. This distributional formula also follows by smoothing \(h\) with rotation averages and taking limits.

If \(S(h_K)\) is singular, the smooth density \(S(\phi)\) is the density of the absolutely continuous part of the positive measure \(S(h_L)\), so \(S(\phi)\ge0\). Its integral is \((d-1)\int\phi=0\), and therefore \(S(\phi)=0\). Its only harmonic solutions have degree one. The degree-one multiplier is positive, so \(\phi=0\). For a polytope \(h_K\) is linear on the full-dimensional open normal cones, so \(S(h_K)\) is supported on the finite union of their walls and is singular. The same argument applies to a countable Minkowski sum of segments of summable lengths, since the nonnegative trace measures add and the union of the generator equators is spherical-null. This proves single-input uniqueness, not blanket injectivity.

## 3. Exact stability exponent and a sharpness family

Normalize spherical area to probability. Let \(f=h_K-h_L\), \(f_p=(f(u)+(-1)^p f(-u))/2\), \(p=0,1\), and let \(Q\) be orthogonal projection away from the zero harmonic spaces in §1. Write
\[
 \beta_p=
 \begin{cases}
 d-k,&p\equiv k\pmod2,\\
 \min(d-k,k+d/2),&p\not\equiv k\pmod2.
 \end{cases}
\]
Then for \(K,L\subset R B^d\) and \(\delta_p=\|(T_{d,k}f)_p\|_2\),
\[
 \|Qf_p\|_2\le C_{d,k}R^{1-\theta_p}\delta_p^{\theta_p},\qquad
 \theta_p=\frac{3}{2\beta_p+3}.
 \tag{8}
\]
The full estimate uses \(\beta=d-k\). The notation \(Q\) is essential when the pair has a nonzero kernel.

The support-function tail estimate needed here is
\[
 \|\Pi_{n\ge N}h_K\|_2\le C_d R N^{-3/2},\qquad N\ge2.
 \tag{9}
\]
To see this without an endpoint Sobolev assumption, let \(U_s\) rotate in any coordinate two-plane and \(D\) be its generator. For every fixed \(u\), \(g_u(s)=h_K(U_su)\) is \(2\pi\)-periodic, \(R\)-Lipschitz and \(g_u''\ge-R\) in distributions: it is a supremum of functions \(\langle x,U_su\rangle\) with second derivative at least \(-R\). Thus the variation of \(g_u'\) on one period is at most \(4\pi R\). Averaging the translation inequality for this derivative around each orbit and over \(u\) gives \(\|(U_s-I)Dh_K\|_1\le C R|s|\); since the difference is bounded by \(2R\), its squared \(L^2\) norm is at most \(C R^2|s|\).

Let \(h^{[N,2N]}\) be the orthogonal harmonic band from \(N\) to \(2N\). On this band a coordinate rotation has integral frequencies \(|m|\le2N\), by restriction of homogeneous polynomials. Set \(s=1/(4N)\); then \(|e^{ims}-1|\ge c s |m|\), so the bound just proved, and commutation of band projection with rotations, give
\(\|D^2 h^{[N,2N]}\|_2^2\le C R^2 N\).
Summing over the finitely many coordinate generators and using \(\Delta_{S^{d-1}}=\sum D^2\) gives \(\|\Delta_{S^{d-1}}h^{[N,2N]}\|_2^2\le C_d R^2N\). The band eigenvalues of \(-\Delta_{S^{d-1}}\) are at least \(N^2\), yielding the squared band bound \(C_d R^2 N^{-3}\). Dyadic summation yields (9).

According to (6)–(7), \(|m_n|\asymp(1+n)^{-\beta_p}\) on the nonzero degrees of parity \(p\); the finite lower-degree exceptions with nonzero multiplier change only the constants. Split \(Qf_p\) at \(N\). The low part has norm at most \(C (1+N)^{\beta_p}\delta_p\) by the multiplier bound, and the high part is at most \(C R N^{-3/2}\) by (9). Optimize at \(N\) comparable to \((R/\delta_p)^{1/(\beta_p+3/2)}\) when this is large. The remaining cases follow directly from the \(L^2\) bound or from \(\delta_p=0\). This proves (8).

For sharpness let \(h(u)=\max(c,u_1)\), \(c=1/2\), the support function of \(\operatorname{conv}(cB^d,e_1)\). Its degree \(n\ge2\) coefficient in (unnormalized) zonal integration is the coefficient of \((t-c)_+\). From Rodrigues and two integrations by parts it equals
\[
 \int_c^1 (t-c) P_n(t)(1-t^2)^\alpha\,dt
 =\frac{\Gamma(\alpha+1)\Gamma(n-1)}{4\Gamma(n+\alpha+1)}
 (1-c^2)^{\alpha+2} P_{n-2}^{(\alpha+2,\alpha+2)}(c),
 \tag{10}
\]
where the Jacobi polynomial on the right is unnormalized. There are no contributions at \(1\), as the differentiated weight there vanishes. The fixed-interior [Jacobi Darboux formula](https://dlmf.nist.gov/18.15.E4_5) gives a nonzero multiple of \(n^{-1/2}\big[\cos(n\pi/3+\varphi)+O(n^{-1})\big]\) for the last polynomial, with a fixed phase \(\varphi\). By the addition theorem, the \(L^2\) norm of the degree-\(n\) harmonic component of \(h\) is the absolute coefficient in (10) times a fixed dimensional constant times \(\sqrt{\dim\mathcal H_n}\asymp n^{(d-2)/2}\). Hence it is \(O(n^{-2})\), and the squared mass in \([N,2N]\) of **either** parity is at least \(c_d N^{-3}\): along each parity three successive phases are displaced by \(2\pi/3\), with mean squared cosine \(1/2\).

Let \(A_N=\exp(\Delta_{S^{d-1}}/N^2)\), and choose a fixed integer \(M\) so \(4M>2\beta_p+3\). Take
\[
 f_N=(I-A_N)^M\,\frac{h(u)+(-1)^p h(-u)}2.
\]
This is a difference of support functions of two convex bodies in one fixed ball. Indeed every \(A_N^j\) is a positive average of rotations and therefore preserves support functions and the ball bound. One can obtain this directly by taking the finite-product limit of the coordinate heat operators \(e^{tD^2}\), each a Gaussian time average of rotations; on harmonic polynomials the usual matrix product formula gives convergence to \(e^{t\Delta}\), and uniform contraction and polynomial density extend it to \(C(S^{d-1})\). Reflection also preserves support functions. Group positive and negative binomial terms as Minkowski sums; all coefficients are fixed and a common ball may be added to make both bodies full-dimensional. A final common rescaling puts them in the unit ball if desired.

On \(n\in[N,2N]\) the heat-difference multiplier is bounded below by a positive constant, and these degrees have no kernel for large \(N\). Consequently \(\|Qf_N\|_2\ge c N^{-3/2}\). On all positive degrees the multiplier is at most \(C\min(1,(n/N)^{2M})\). Using (6)–(7) and the per-degree \(O(n^{-2})\) norm from (10) gives
\[
 \|T_{d,k}f_N\|_2^2
 \le C\sum_{n\ge1}(1+n)^{-2\beta_p-4}\min(1,(n/N)^{4M})
 \le C' N^{-2\beta_p-3}.
\]
The constant mode vanishes. Thus any uniform exponent larger than \(3/(2\beta_p+3)\) in (8) fails, even for full-dimensional inputs in a fixed ball. Choosing the matched parity proves sharpness of the full exponent. No ordinary projection-volume or brightness data are being substituted for the Minkowski mean.
