# The joint exponent–degree transition for Fourier majorants

Research manuscript. Independently checked internally; not externally refereed.

For \(N\ge1\), let \(B_p(N)\) be the greatest ratio of the \(L^p(\mathbb T)\) norm of a trigonometric polynomial supported on a nonempty \(\Lambda\subset\{1,\dots,N\}\) with coefficients of modulus at most one, to the \(L^p(\mathbb T)\) norm of \(\sum_{n\in\Lambda}z^n\). Haar measure has mass one. For every fixed positive integer \(m\), uniformly on the whole interval \(2m\le p\le 2m+2\), and for all \(N\ge N_m\),
\[
 \log B_p(N)\asymp_m \min\{p-2m,\ 2m+2-p\}\log N.
 \tag{1}
\]
On \(1\le p\le2\) the same assertion holds with \((2-p)\log N\), with absolute constants and threshold. At the even endpoints \(B_p(N)=1\) exactly. The lower bounds use real signs, and for each interval one and the same sequence of signed supports works simultaneously for every \(p\) in that interval. Thus at a fixed even exponent the shrinking window is exactly of order \(1/\log N\); no exact limiting profile within that window or sharp fixed-\(p\) power constant is claimed.

**Exact relation to prior work.** [Green–Ruzsa, *Math. Proc. Camb. Phil. Soc.* 137 (2004), 511–517, Problem 2, Theorem 3 and Lemma 4](https://arxiv.org/pdf/math/0303244#page=3) prove fixed-\(p=3\) power growth via lacunary products, with the all-fixed-non-even-\(p>2\) conclusion due to [Mockenhaupt–Schlag, *J. Funct. Anal.* 256 (2009), 1189–1237](https://doi.org/10.1016/j.jfa.2008.06.005). Those settle the older qualitative conjecture and are not claimed anew. The standard four-term construction from the latter has the two high adjacent frequencies \(k,k+1\) in its two factors (as recorded also in [Bonami–Révész, Theorem 11](https://arxiv.org/pdf/0707.3023#page=6)); when both resonant indices exceed half the even exponent, its first \(p\)-derivative of the norm-power difference is zero. The alternative elementary base below has one low and one high frequency. Linear endpoint gaps themselves have primary antecedents: [Krenedits' three-term work](https://arxiv.org/abs/1006.0409) includes small-interval endpoint derivatives, and [Pan–You–Wang–Zhou–Chen et al., arXiv:2609.09740v2, equation (15) and §6](https://arxiv.org/pdf/2609.09740v2#page=11) proves the stronger prescribed three-term comparison for every remaining interval, with estimates that imply a linear gap at either even endpoint. This note gives a short four-term proof of a suitable base without the three-term analytic estimates. Its new conclusion is the uniform two-parameter order (1) and a fixed lacunary construction valid up to the even endpoints, not an existence result for a single fixed exponent or a solution of the three-term conjecture.

## 1. A four-term base with linear endpoint gaps

Put \(s=p/2\). Let \(c_\ell(s)\) denote the Fourier coefficients of \(a_s(e^{i\theta})=|1+e^{i\theta}|^{2s}\), so \(c_{-\ell}=c_\ell\) are real, \(c_0>0\). For \(\ell\ge1\),
\[
 (s+\ell)c_\ell(s)=(s+1-\ell)c_{\ell-1}(s).
 \tag{2}
\]
Indeed \(c_\ell(s)\) is a common positive constant times \(\int_{-\pi/2}^{\pi/2}\cos^{2s}u\cos(2\ell u)\,du\). Integrate the derivative of \(\cos^{2s+1}u\sin((2\ell-1)u)\) and use the two product-to-sum identities. The boundary terms vanish in the entire range \(s\ge1/2\) used here.

For \([2m,2m+2]\) take \(k=m+2\), and for \([1,2]\) take \(k=2\). The polynomials
\[
 P_+(z)=(1+z)(1+z^k),\qquad P_-(z)=(1+z)(1-z^k)
\]
have the same four distinct frequencies. If \(M_\pm(p)=\int_\mathbb T|P_\pm|^p\), the Fourier expansion in the second factor and Parseval give
\[
 M_-(p)-M_+(p)=-4\sum_{j\ge1,\ j\ {\rm odd}}c_{kj}(s)c_j(s).
 \tag{3}
\]
Indeed the only pairs of indices contributing are \((-kj,j)\); the shift of the second factor introduces \((-1)^j\) for \(P_-\). The series is absolutely convergent by Cauchy–Schwarz even without using any smoothness.

For \(m<s<m+1\), \(c_k(s)<0\) by (2), with exactly one negative factor in its recurrence product. Also \(c_1>0\), and (2) gives
\[
 c_1(s)|c_k(s)|\asymp_m(s-m)(m+1-s).
 \tag{4}
\]
All factors other than those vanishing at \(s=m,m+1\) are uniformly bounded away from zero after extracting their signs. For every \(j\ge1\), \(|c_j|\le c_1\). If \(s\ge1\) and \(\ell>k\), the recurrence gives
\[
 \frac{|c_\ell|}{|c_{\ell-1}|}
   =\frac{\ell-s-1}{\ell+s}\le\frac{\ell-2}{\ell+1}
\]
in the open interval. Telescoping yields \(|c_{kj}|\le |c_k|(k-1)k(k+1)/[(kj-1)kj(kj+1)]\le |c_k|j^{-3}\). Hence the terms \(j\ge3\) of (3) have total absolute value strictly less than half the magnitude of its \(j=1\) term. The same comparison is valid at the endpoints by continuity, where all \(c_{\ell\ge k}\) vanish. On \([1,2]\) instead, \(1/2\le s\le1\) and \(k=2\): the ratio in (2) is at most \((\ell-1)/\ell\) in absolute value for \(\ell\ge2\), so \(|c_j|\le c_1/j\), \(|c_{2j}|\le |c_2|/j\). Again the tail has less than half the first-term magnitude, since \(\sum_{j\ge3,\ {\rm odd}}j^{-2}<1/2\). Now \(c_1|c_2|\asymp 1-s\) and \(c_2<0\) for \(s<1\). We have proved throughout both types of intervals
\[
 M_-(p)-M_+(p)\ge c\,d(p),\qquad
 d(p)=
 \begin{cases}
 \min(p-2m,2m+2-p)&(2m\le p\le 2m+2),\\
 2-p&(1\le p\le2),
 \end{cases}
 \tag{5}
\]
with the stated dependence of constants. The upper bound \(M_+(p)\le4^p\) and positivity are uniform on each interval.

## 2. A fixed lacunary base even when \(p\) tends to an endpoint

Here is why the base \(D\) of the lacunary product need not diverge when the gap in (5) tends to zero. For \(b_p(x)=|P_\pm(e^{2\pi ix})|^p\), the preimage average under \(x\mapsto Dx\bmod1\) is
\[
 \mathcal L_D b_p(x)=D^{-1}\sum_{j=0}^{D-1} b_p((j+x)/D),\qquad x\in[0,1].
\]
Write \(R(p,x)=\mathcal L_D b_p(x)-\int b_p\). If \(p\) is an even endpoint, \(b_p\) is a trigonometric polynomial of degree at most \((p/2)(k+1)\). Take \(D\) larger than the degrees at the endpoints; then \(R=0\) there, exactly, by summing its characters.

On \([2m,2m+2]\), \(\partial_p^2 b_p=|P_\pm|^p(\log|P_\pm|)^2\), set to zero at zeros, is uniformly Lipschitz in \(x\): the scalar \(u^p(\log u)^2\) has uniformly bounded derivative on \(0<u\le4\) when \(p\ge2\) ranges over the interval, and \(|P_\pm|\) is Lipschitz. The Riemann-sum error for this second derivative is \(O_m(D^{-1})\) uniformly in \(p,x\). Bounding a function with two zero endpoints by its second derivative times half the product of the distances to those endpoints therefore gives
\[
 |R(p,x)|\le C_m\,d(p)/D.
 \tag{6}
\]
For \([1,2]\) use the first \(p\)-derivative instead and the single zero endpoint \(p=2\). The function \(u^p\log u\) is uniformly \(1/2\)-Hölder on \([0,4]\) for \(1\le p\le2\) (its derivative near zero is bounded by \(C u^{-1/2}\)). Thus there \(|R(p,x)|\le C(2-p)D^{-1/2}\). All differentiation under integrals is justified by the continuous extension of the displayed expressions at zeros and compactness.

For a nonnegative \(b\) and \(T_D(x)=Dx\bmod1\), put \(\mathcal L_{D,b}h=\mathcal L_D(bh)\). Then
\[
 \int\prod_{i=0}^{L-1}b(T_D^i x)\,dx=\int \mathcal L_{D,b}^{\,L}1(x)\,dx .
\]
If \(A_-\le\mathcal L_D b\le A_+\) pointwise with \(A_-\ge0\), positivity gives \(A_-^L\le\mathcal L_{D,b}^{\,L}1\le A_+^L\) by induction. Choose one large integer \(D>k+1\), fixed for the entire exponent interval, so that the errors from (6) or its lower-interval analogue are each at most \(c\,d(p)/4\) for the \(c\) in (5). This yields a ratio of the \(p\)-th norm powers of \(\prod_{i=0}^{L-1}P_-(z^{D^i})\) and \(\prod_{i=0}^{L-1}P_+(z^{D^i})\) at least \((1+c' d(p))^L\), with \(c'>0\) independent of \(p,L\). The supports agree, and all coefficients are distinct-carry products of the original signs because all digits are \(<D\). Their degrees are \(<D^L\). Multiplying by \(z\) moves them into \(\{1,\dots,N\}\) for \(L=\lfloor\log_D N\rfloor\). Taking \(p\)-th roots proves the lower bound in (1) for \(N\ge D^2\).

## 3. Upper bound and endpoint scope

For any such numerator \(F\) and its positive idempotent majorant \(G\), at the nearest even endpoint \(q\) one has \(\|F\|_q\le\|G\|_q\) by the even-moment identity and triangle inequality. Every polynomial \(H\) on these frequencies satisfies \(\|H\|_\infty\le N\|H\|_1\) by the individual Fourier coefficient bound. Thus for \(p\ge q\ge1\), log-convex interpolation with \(L^\infty\) and monotonicity for \(G\) give
\[
 \frac{\|F\|_p}{\|G\|_p}
   \le \frac{N^{1-q/p}\|F\|_q}{\|G\|_q}\le N^{1-q/p}.
\]
For \(p\le q\), apply the same interpolation to \(G\) and monotonicity to \(F\), to get a bound \(N^{1-p/q}\). Taking \(q=2\) for \(p\in[1,2]\) and the nearer even endpoint on every other interval completes (1). In particular \(p_N\) approaching a fixed even \(q\) has \(B_{p_N}(N)\to1\) if \(|p_N-q|\log N\to0\) and \(B_{p_N}(N)\to\infty\) if \(|p_N-q|\log N\to\infty\).
