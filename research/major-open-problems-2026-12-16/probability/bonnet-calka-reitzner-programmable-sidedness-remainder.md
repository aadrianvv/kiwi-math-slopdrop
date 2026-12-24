# Prescribed fractional-power corrections for well-spread Poisson line sidedness

This is a quantitative companion to *A superlogarithmic remainder for the sidedness of well-spread Poisson line cells*. The original [Bonnet–Calka–Reitzner logarithmic remainder question, Adv. Math. 324 (2018), p. 205](https://arxiv.org/pdf/1608.07979#page=3), is already refuted there by any infinite summable atomic perturbation of a positive smooth directional density in the plane. Here we give an exact family of larger corrections: every power strictly between logarithmic and linear in the sense of every exponent \(\beta\in(0,1)\) occurs with an explicit positive leading coefficient. The class is still well spread, dominating arc length everywhere.

Fix \(0<\beta<1\), take \(\alpha=(\sqrt5-1)/2\), and in signed-offset coordinates use the unoriented angular measure
\[
 \nu(d\theta)=d\theta+\sum_{j\ge1}j^{-1/\beta}\delta_{\pi\{j\alpha\}}(d\theta),
 \qquad 0\le\theta<\pi .
\]
Write \(\widetilde\nu\) for its antipodally symmetric extension before normalization, \(b=\frac14|\sin|*\widetilde\nu\), \(q=b^{-1/2}\), \(T=\int_0^{2\pi}q\), and \(d_*(\theta)=1/[T b(\theta)q(\theta)]\). For the typical cell side count \(N\), we prove
\[
 \log P(N=n)=-2n\log n+(2+2\log(T/2))n+D_\beta n^\beta+o(n^\beta),
 \quad
 D_\beta=2\csc(\pi\beta)\int_0^\pi d_*(\theta)^\beta\,d\theta>0 . \tag{1}
\]

## 1. A uniform parity estimate on the first \(K\) directions

Let \(K=\lceil n^\beta\log n\rceil\), and call the two different directed versions of each of the first \(K\) atoms good. Their minimal circular separation in the \(U=\int q\) coordinate of period \(T\) is at least \(c/K\). Indeed the golden-mean rotation satisfies \(\|k\alpha\|\ge c/|k|\) for every nonzero integer \(k\): taking the nearest integer \(\ell\), the product of \((k\alpha-\ell)\) with its algebraic conjugate has nonzero integer modulus at least 1, and the conjugate factor has modulus at most \(C|k|\). The \(U\) change is bi-Lipschitz and complements opposite angles consistently.

Use the exact decomposition by pinned side sets of the counterexample companion, equations (3)–(5), with \(\rho_\vartheta=A_\vartheta/[b(\vartheta)q(\vartheta)]\), \(H_n=T^{2n}/[n(2n)!]\). For a pinned set \(F\) of total size \(r\), let \(r_g\) be its number of good pins and \(r_t=r-r_g\). The all-odd fine-interval event in the angular factor \(D_{n,F}\) concerns \(L=2n-r\ge n\) iid points uniformly distributed in \(U\). If \(r_g\ge1\), coarsen to the intervals between the good pins. The fine parity requirement implies a specified coarser parity in each interval, namely the parity of the number of fine intervals contained in it. Each coarse probability is at least \(c/K\). For any such coarse parity pattern, compatible with the total \(L\), its probability is
\[
 2^{1-r_g}(1+o(1)),
\]
uniformly over all good pin sets and all compatible patterns, with the error decaying faster than any power of \(n^{-1}\). To verify this, expand the parity indicator in the \(2^{r_g}\) sign characters. The all-plus and all-minus signs together give \(2^{1-r_g}\). For a sign vector with \(k\) minus signs different from 0 and \(r_g\), the single-point sign expectation has modulus at most \(\exp[-c\min(k,r_g-k)/K]\); its \(L\)-th power is the contribution in absolute value before the \(2^{-r_g}\) prefactor. The sum over nonconstant signs is bounded by
\[
 2\big[(1+e^{-c n/K})^{r_g}-1\big],
\]
which has the stated smallness since \(r_g\le 2K\) and \(n/K\) grows polynomially up to a logarithm. If \(r_g=1\) the compatible event is sure, and if \(r_g=0\) use the bound 1.

It follows from the exact odd-occupancy expression for \(D_{n,F}\) and \((2n)!/(2n-r)!\le(2n)^r\) that
\[
 D_{n,F}/H_n\le C n(n/T)^{r_g}(2n/T)^{r_t}.
\]
This includes the explicit unpinned normalization when \(r=0\). The uniform bound \(R_n f_{\theta,n}(0)\le Cn\) from the counterexample companion therefore yields
\[
 P(N=n)/H_n \le
 C n^2 \prod_{\vartheta\ {\rm good}}(1+n\rho_\vartheta/T)
           \prod_{\vartheta\ {\rm other}}(1+2n\rho_\vartheta/T). \tag{2}
\]
In particular the log tail product is \(O(n K^{1-1/\beta})=o(n^\beta)\).

## 2. Lower bound on all good subsets by a tilted closure density

Now restrict \(F\) to subsets of the good pins, so \(r\le2K=o(n)\) and no other pins are used. The all-odd probability itself then has the uniform asymptotic just proved. The factorial ratio has lower bound \((2n)^r\exp[-C K^2/n]\) for these \(r\), by multiplying \(1-j/(2n)\), \(0\le j<r\). Thus
\[
 D_{n,F}/H_n\ge c n(n/T)^r e^{-C K^2/n}
\]
for \(r\ge1\); the unpinned formula also meets this bound.

We next give a large angular event under the normalized fixed-pin angle integral. For \(r\ge1\) sample \(L=2n-r\) iid points conditioned on all pinned intervals having odd occupancy; keep every second order statistic on each interval together with its start pin. This is exactly the Dirichlet(2) reference law from the finite-mixed companion. For any circle function of bounded variation the selected sum differs from half the sum over the \(L\) iid points by \(O(r+\operatorname{Var}(g))\) when \(\|g\|_\infty\) is bounded. In particular the selected empirical positions are \(o(1)\)-close to the uniform circular \(U\)-mesh in cumulative discrepancy, with conditioned probability \(1-o(1)\) uniformly in \(F\). In fact a CDF bound \(C\sqrt{K/n}\) for the iid points has unconditional failure at most \(C n e^{-c C^2 K}\) by binomial Chernoff on an \(n\)-mesh. The parity mass is at least \(c2^{-r}\), so choosing the fixed constant \(C\) sufficiently large and using the deterministic discrepancy \(O(r/n)\) proves the assertion. On this event, maximal gap tends to zero and in every direction a fixed positive fraction of the \(w_i=v(\theta_i)/b(\theta_i)\) have scalar projection bounded away from zero in absolute value.

For the same conditioned iid points, the vector sum of \(g(U)=w(\theta(U))\) has second moment \(O(n)\), uniformly over these pin sets, because \(\int g(U)\,dU=0\) by antipodality. To check the effect of parity, in the sign-character expansion the two constant-sign terms give the unconditioned second moment after normalization. For any nonconstant sign vector let \(a_\eta=E[\eta_{J(U)}]\), with \(J(U)\) the pin interval. Its absolute contribution before the factor \(2^{-r}\) is bounded by \(C n^2 |a_\eta|^{L-2}\): expanding the square leaves at most two marked samples and the others contribute the power of \(a_\eta\). Summing using the previous bound for nonconstant signs gives \(o(1)\), even after multiplication by \(Cn^2\). The parity mass divided by \(2^{-r}\) tends uniformly to 2, proving the second-moment estimate. By Markov and the deterministic selection discrepancy for this Lipschitz function, with probability at least \(3/4\) one has \(|m|=|\sum_i w_i|\le C(K+\sqrt n)\). Intersect with the angular mesh event, giving probability at least \(1/2\). The no-pin case can alternatively use the earlier exact unpinned asymptotic.

Here a central limit density at one fixed point would not suffice, since \(K\) can exceed \(\sqrt n\). For any of the preceding good arrays let \(S=\sum E_iw_i\) with independent rate-one exponentials. Its log moment-generating function is
\[
 \Lambda(t)=-\sum_i\log(1-t\cdot w_i).
\]
Within a fixed small ball, the denominators are bounded above and below and the angular spread gives \(c n I\le \Lambda''(t)\le C n I\), while \(\Lambda'(0)=m\). On the sphere of radius \(2|m|/(c n)\), the radial derivative is strictly positive when \(m\ne0\), since \(t\cdot\Lambda'(t)\ge t\cdot m+c n|t|^2\). This radius is \(o(1)\), so the minimum inside that closed ball has \(\Lambda'(t)=0\) and \(|t|\le C |m|/n\); if \(m=0\) use \(t=0\). Under this Esscher tilt the exponential rates become \(1-t\cdot w_i\), all in a fixed compact subinterval of \((0,\infty)\), and \(S\) is centered. A uniform two-dimensional Fourier local limit has tilted density at 0 at least \(c/n\). Explicitly the centered characteristic function at scale \(n^{-1/2}\) has modulus at most \((1+c|y|^2/n)^{-cn}\) by angular spread, and on bounded \(y\) its log differs from \(-y^\top(\Lambda''(t)/n)y/2\) by \(O(|y|^3/\sqrt n)\). The uniform integrable tail bound and the uniform positive definiteness and upper bound on \(\Lambda''(t)/n\) give the stated positive density bound by Fourier inversion. Untilt at zero using \(\Lambda(t)\ge t\cdot m\ge-C |m|^2/n\), to obtain
\[
   f_{\theta,n}(0)\ge \frac{c}{n}e^{-C(K^2/n+1)}. \tag{3}
\]
On the angular event \(R_n\to1\) uniformly by the bounded-variation Jacobian estimate of the counterexample companion. Its fixed positive probability and (3) give the same lower bound for \(E_F[R_n f_{\theta,n}(0)]\), uniformly for all good pin subsets.

With the normalization lower bound and the exact pin disintegration, summing every good subset gives
\[
 P(N=n)/H_n\ge
 c\,e^{-C(K^2/n+1)} \prod_{\vartheta\ {\rm good}}(1+n\rho_\vartheta/T).
\]
Since \(K^2/n=o(n^\beta)\), this and (2) show
\[
 \log(P(N=n)/H_n)
 =\sum_{\vartheta\in\mathcal A}\log(1+n\rho_\vartheta/T)+o(n^\beta). \tag{4}
\]

## 3. Evaluation of the angular product

The two directed versions of each atom have identical weight, so the sum in (4) is
\[
 2\sum_{j\ge1}\log\bigl(1+d_*(\pi\{j\alpha\})(j/n^\beta)^{-1/\beta}\bigr).
\]
The multiplicative angular function \(d_*\) is positive continuous and bounded. Dividing by \(n^\beta\), use equidistribution of \(j\alpha\) modulo 1 and Riemann sums in \(j/n^\beta\) to obtain
\[
 \frac{2}{\pi}\int_0^\pi\int_0^\infty
              \log(1+d_*(\theta)t^{-1/\beta})\,dt\,d\theta .
\]
Indeed on any compact interval of \(t\) bounded away from zero, continuous test averages along a macroscopic block of indices follow by subtracting two equidistributed prefix sums; approximate jointly continuous integrands by a finite partition in \(t\). The truncated tail \(t>R\) is bounded uniformly after normalization by \(C R^{1-1/\beta}\), and the initial part \(t<\epsilon\) by \(C\epsilon(1+|\log\epsilon|)+o(1)\), by summing the bounds \(C t^{-1/\beta}\) and \(C(1+|\log t|)\) respectively. Finally substitution and integration by parts give \(\int_0^\infty\log(1+d t^{-1/\beta})dt=\pi d^\beta/\sin(\pi\beta)\). This produces \(D_\beta\). Stirling for \(H_n\) now proves (1).

This result prescribes an exponent for the **remainder after the necessarily correct linear term**; it does not assert a sharp expansion for every possible atom-position/weight arrangement, nor is any change to the smooth-case equivalent needed.
