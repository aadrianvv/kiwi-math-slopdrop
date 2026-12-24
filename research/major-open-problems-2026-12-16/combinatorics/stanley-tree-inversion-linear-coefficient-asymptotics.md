# Sharp coefficient asymptotics for Stanley's tree-inversion polynomial at and below the linear scale

[Richard Stanley, *Some open problems in enumerative combinatorics*, Foatafest, 7 July 2000](https://math.mit.edu/~rstan/trans.html), [slide 16](https://math.mit.edu/~rstan/transparencies/foata.pdf#page=16), asks for coefficient asymptotics of the rooted-forest inversion polynomials \(I_n(q)\). We give an exact equivalent and a uniform first correction for every growing inversion count \(k\le Cn\), for each finite \(C\), including \(k=o(n)\). The usual Airy weak limit on the \(n^{3/2}\) scale (Flajolet–Poblete–Viola 1998; see also [Cai–Holmgren–Janson–Johansson–Skerman, AoFA 2018 §1.1](https://drops.dagstuhl.de/storage/00lipics/lipics-vol110-aofa2018/LIPIcs.AofA.2018.15/LIPIcs.AofA.2018.15.pdf#page=2)) does not give these rare coefficients. [Alsmeyer–Bostan–Raschel–Simon, Remark 2.5(a) and Remark 5.3](https://arxiv.org/pdf/2112.03016#page=22) already give the fixed real evaluation asymptotics \(I_n(q)/n!\sim A(q)\lambda(q)^n\); our claim is local extraction in the other variable uniformly down to an approaching-zero saddle. Ordinary coefficient log-concavity in all degrees is already due to Huh via cographic \(h\)-vectors, as stated by [Sokal, 2014 slide 30](https://semflajolet.math.cnrs.fr/wp-content/uploads/2022/03/Sokal-slides-IHP.pdf#page=31). No claim about full-range coefficient asymptotics or the unnormalized Hankel-total-positivity conjecture is made.

Let \(c_{n,k}=[z^k]I_n(z)\). For \(0<q<1\), let \(r(q)>0\) be the smallest positive real root of
\[
E_q(-r)=0,\qquad E_q(w)=\sum_{j\ge0}q^{\binom j2}\frac{w^j}{j!},
\]
and put \(\lambda(q)=1/[(1-q)r(q)]\), \(A(q)=1/r(q)\). With \(\mathcal D=q\,d/dq\), write \(f_j=\mathcal D^j\log\lambda\), \(b=f_2\), and
\[
U(q)=-\frac{\mathcal D^2A}{2A}
      +\frac{\mathcal DA}{2A}\frac{f_3}{b}
      +\frac{f_4}{8b}-\frac{5f_3^2}{24b^2}.
\]
The strictly increasing map \(f_1:(0,1)\to(0,\infty)\) is onto. Set \(q=q_{n,k}=f_1^{-1}(k/n)\). Uniformly for \(k\to\infty\), \(k\le Cn\),
\[
\boxed{\quad c_{n,k}
  =\frac{n!\,A(q)\lambda(q)^n q^{-k}}{\sqrt{2\pi n\,b(q)}}
       \left[1+\frac{U(q)}{n\,b(q)}+O_C(k^{-2})\right].\quad}              \tag{1}
\]
In particular, for every such \(C\) and for \(k\to\infty,\ k\le Cn\), the logarithmic discrete curvature is
\[
\log\frac{c_{n,k}^2}{c_{n,k-1}c_{n,k+1}}
       =\frac1{n\,b(q_{n,k})}+O_C(k^{-2}).                              \tag{2}
\]
For each fixed integer \(k\ge1\), \(c_{n,k}/n!=n^k/(2^k k!)+O_k(n^{k-1})\), and \(c_{n,0}=n!\).

## 1. Spectral realization and analytic gap

Add a root labelled 0 to a rooted forest on \([n]\). By [the Kreweras equidistribution in the exact convention of Stanley](https://math.mit.edu/~apost/papers/GeneralizedParking.pdf#page=1), the statistic on a parking preference word \((a_i)\in[n]^n\) is \(\binom{n+1}{2}-\sum_i a_i\). If its histogram is \(d_j=\#\{i:a_i=j\}\), its heights \(h_0=h_n=0,\ h_i=\sum_{j\le i}d_j-i\) are nonnegative, with each step at least \(-1\); the inversion statistic is \(\sum_{i=1}^n h_i\), and the number of preference words with these heights is \(n!/\prod_i(h_i-h_{i-1}+1)!\). Hence
\[
 \frac{I_n(z)}{n!}=(K(z)^n)_{00},\qquad
 K(z)_{ij}=\begin{cases}z^j/(j-i+1)!&j\ge i-1,\\0&j<i-1,\end{cases}
 \quad i,j\ge0.                                                       \tag{3}
\]
This matrix is Hilbert–Schmidt on \(\ell^2(\mathbb Z_{\ge0})\) for \(|z|<1\) and holomorphic there, since the norm of the constant coefficient of each column \(j\) is bounded by the same square-summable reciprocal-factorial bound. At zero \(K(0)=(e_0+e_1)e_0^*\) is a projection. For real \(0<q<1\), it is positive irreducible (all upward jumps and every one-step downward jump are possible), with spectral radius at least 1 from the all-zero loop. The compact positive-operator Perron theorem gives a simple positive eigenvalue \(\lambda\) equal to the spectral radius, with strictly positive right and left eigenvectors \(v,w\), normalized by \(\sum_i w_i v_i=1\). Its spectral projection has strictly positive \(00\) entry \(A=w_0v_0\). Analytic perturbation gives analytic local branches of these eigenvalue and projection entries, including at zero. In fact \(\lambda(0)=A(0)=1\) and \(\lambda'(0)=e_0^*K'(0)(e_0+e_1)=1/2\).

For every real \(q>0\) in the disk, if \(K(qe^{it})g=\zeta g\) with \(|\zeta|\ge\lambda(q)\), then \(K(q)|g|\ge|\zeta||g|\). Pairing with \(w\) forces equality coordinatewise and \(|g|\) is proportional to the positive Perron vector. Thus each triangle inequality was equality. In row \(i\), its loop term implies \(e^{iti}=\zeta/|\zeta|\). Rows 0 and 1 therefore force \(t\in2\pi\mathbb Z\) and \(\zeta=\lambda(q)\). This proves the real spectral gap and a strict radius drop for nontrivial twists. For \(q\) in a compact subinterval of \((0,1)\), the drops are uniform on closed angular sets outside any fixed neighborhood of zero: apply upper semicontinuity of radius to \(K(qe^{it})/\lambda(q)\) and the resolvent integral on a circle with radius \(<1\) above the compact family's spectral radii. Locally at \(t=0\) the same contour estimate controls the spectral complement of the analytic simple eigenvalue. For all small \(|z|\), the circle separating the spectrum near 0 from the eigenvalue near 1 works uniformly, independently of \(\arg z\).

The Mallows–Riordan identity (equivalently the formula printed by Stanley on the same slide) gives
\[
 \sum_{n\ge0}\frac{I_n(q)}{n!}u^n
    =\frac{E_q'( u/(q-1) )}{E_q( u/(q-1) )}.
\]
By the real spectral gap in (3) the nearest pole is the real simple resolvent pole \(1/\lambda(q)\), and comparison locates the smallest positive \(r=1/[(1-q)\lambda(q)]\). The root of \(E_q\) there is simple, since \(E_q'(w)=E_q(qw)\) and no smaller modulus zero is possible (each zero yields a pole of \(E_q'/E_q\)). The pole coefficient, in the normalization \(A/(1-\lambda u)\), is \(A=1/r\). This verifies the stated parameters.

## 2. The saddle exists at every finite positive density

The Doob transition \(Q_q(i,j)=K(q)_{ij}v_j/(\lambda v_i)\) has invariant probability \(\pi_q(i)=w_i v_i\). Differentiating the simple eigenvalue and summing the nonnegative terms first shows \(f_1(q)=\sum_i i\,\pi_q(i)\). More generally the stationary exponential moment of the sum of the next \(n\) heights is
\[
 E_{\pi_q}\exp\left(t\sum_{j=1}^n H_j\right)
   =\lambda(q)^{-n}\langle w,K(qe^t)^n v\rangle.
\]
The local analytic spectral decomposition therefore gives variance per step tending to \(f_2(q)\): the two derivatives of the logarithm of the analytic prefactor are \(O(1)\), and the spectral remainder and its derivatives at zero decay exponentially. For even \(n\), condition on all the even heights. The odd heights are independent one-step interiors of two-step bridges. Every \(0\) to \(0\) bridge has positive probabilities of the interiors 0 and 1, so it has variance bounded below by a positive constant depending on \(q\). Such bridges have a positive stationary expected fraction \(\pi_q(0)(Q_q^2)_{00}\). Conditional variance thus gives \(f_2(q)>0\), making \(f_1\) strictly increasing, and \(f_1(q)\sim q/2\) at zero.

For the other endpoint, \(\lambda(q)\uparrow e\) as \(q\uparrow1\). Row and column sums of \(K(1)\) are at most \(e\), giving the upper bound by the Schur test. Repeated \(0\)-to-\(0\) loops give \(\lambda(q)\ge[(K(q)^j)_{00}]^{1/j}\) for each fixed \(j\). Let \(q\uparrow1\), then \(j\to\infty\), and use Cayley's formula \(I_j(1)=(j+1)^{j-1}\) and Stirling. (Monotonicity also follows directly from entrywise order.)

Suppose \(f_1\) stayed bounded. Then \(\pi_q\) is tight at \(q\uparrow1\). Rescale \(v\) to \(v_0=1\); for every fixed \(i\), the eigenvector equations along a positive path \(0\to i\) and one \(i\to0\) bound \(v_i\) above and below by positive constants uniform for \(q\) near 1. Along a subsequence all \(v_i\) and all \(\pi_q(i)\) converge, with the latter limiting to a probability \(\pi\). The entrywise limit \(Q(i,j)=K(1)_{ij}v_j/(e v_i)\) has row sums at most one by Fatou. Tightness permits taking the limit in each stationarity equation (\(0\le Q_q(i,j)\le1\)), so \(\pi Q=\pi\). Any state of positive \(\pi\)-mass propagates this positivity along every admissible transition by this identity, so all \(\pi_i>0\). Summing the identity over \(j\) now forces every row sum to be 1. But by cancellation of the \(v\)'s its return probabilities are
\[
 Q^j(0,0)=e^{-j}(K(1)^j)_{00}
       =e^{-j}\frac{(j+1)^{j-1}}{j!}=O(j^{-3/2}).
\]
Thus state zero is transient, impossible for an invariant probability giving it positive mass (apply recurrence of a stationary sequence to the event \(H_0=0\)). Consequently \(f_1(q)\to\infty\).

## 3. Uniform coefficient extraction

Fix \(C>0\), and choose a closed upper cutoff \(q_*<1\) above \(f_1^{-1}(C)\). Write \(N=n b(q)\) in this section only. On \(0<q\le q_*\), \(b(q)\asymp_C q,\ f_1(q)\asymp_C q\), hence \(N\asymp_C k\). All fixed positive-order logarithmic derivatives of \(\log\lambda(q)\) and of \(A(q)\) are \(O_C(q)\) near the real interval, including their holomorphic extensions to a uniform local angular strip \(|t|<\delta\). This follows near zero from analyticity and elsewhere from compactness and the simple-eigenvalue gap.

For all sufficiently small \(q\), the analytic power series \(\log\lambda(z)=z/2+\sum_{j\ge2}\ell_j z^j\) has real coefficients. The bound \(1-\cos(jt)\le j^2(1-\cos t)\) gives, uniformly in \(-\pi\le t\le\pi\),
\[
 \Re\log\lambda(qe^{it})-\log\lambda(q)
     \le -c q(1-\cos t).
\]
On \(q\) bounded away from zero, the Taylor expansion near zero angle gives the same local quadratic bound for \(|t|\le\delta\), and the strict twist radius drop from §1 controls the rest. The complementary spectrum everywhere needed is bounded by a fixed smaller exponential factor. Hence in Cauchy's integral for (1) the part outside \(|t|\le N^{1/16}/\sqrt N\) is negligible at the order of the desired error, after dividing by \(\lambda(q)^nq^{-k}/\sqrt N\). For example in the small-\(q\) case integrate the bound \(e^{-cN t^2}\), rather than losing a prefactor \(n\).

Put \(u=t\sqrt N\) on the remaining symmetric interval. The cancelation \(k=n f_1(q)\) leaves the exponent
\[
 n\bigl(\log\lambda(qe^{it})-\log\lambda(q)-it f_1(q)\bigr)
   =-\frac{u^2}{2}
    -i\frac{f_3}{b}\frac{u^3}{6\sqrt N}
    +\frac{f_4}{b}\frac{u^4}{24N}
    +i\frac{f_5}{b}\frac{u^5}{120N^{3/2}}
    +O_C(u^6/N^2).
\]
Expand \(A(qe^{it})\) through degree three and this exponential through order \(N^{-3/2}\) before integrating. The odd terms integrate to zero, while the \(u^2,u^4,u^6\) Gaussian moments \(1,3,15\) give exactly \(A\,U/N\). The integrated remainder is \(O_C(N^{-2})\) after factoring out the leading Gaussian: on \(|u|\le N^{1/16}\), the cubic exponent correction has absolute value \(O_C(N^{-5/16})\), and Taylor remainders are bounded by \(O_C(N^{-2})\) times a fixed polynomial in \(|u|\) times \(e^{-u^2/2}\). The uniform spectral remainder is exponentially small, including when \(k/n\to0\). This proves (1).

Finally \(q(a)=f_1^{-1}(a)\) is real analytic down to \(a=0\), \(b(q(a))=a\,B(a)\) with \(B>0\) analytic there, and \(U(q(a))\) is analytic there since \(f_j(q)/b(q)\) is. With \(a=k/n\), the second derivative in \(a\) of \(\log\lambda(q(a))-a\log q(a)\) is \(-1/b(q(a))\). Its finite second difference at spacing \(1/n\), after multiplication by \(n\), differs from \(-1/[n b(q(a))]\) by \(O_C(k^{-2})\), using \(|(1/b(q(a)))'|=O_C(a^{-2})\). The second difference of the other explicit logarithmic terms is \(O_C(k^{-2})\) as well: \(\log A\) is smooth, \(\log b=\log a+\log B(a)\), and the correction is a smooth bounded function of \(a\) divided by \(k\). The remaining error in (1) is already \(O_C(k^{-2})\). This proves (2). For fixed \(k\), extracting on any small fixed circle in (3) reduces to \([z^k] (A(z)\lambda(z)^n)\) up to an exponentially small error; its leading term is \(n^k/(2^k k!)\).
