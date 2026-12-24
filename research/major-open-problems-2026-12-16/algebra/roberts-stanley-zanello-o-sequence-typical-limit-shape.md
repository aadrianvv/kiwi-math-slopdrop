# The typical length-\(n\) \(O\)-sequence has an explicit limit shape

Companion to [the length-\(n\) logarithmic enumeration](roberts-stanley-zanello-o-sequence-count-sharp-logarithmic-asymptotic.md). Use that manuscript's notation \(L(n)\), \(C=\pi^2/4\), \(x_k^*=\log((k+2)/k)\) for \(k\ge1\), and set \(x_0^*=\infty\).

**Theorem.** Choose uniformly from the \(L(n)\) numerical \(O\)-sequences of total mass \(n\), and put \(\beta=\pi/(2\sqrt n)\). Continue the vector by zeros, and define \(H_n(x)=\beta h_{\lfloor x/\beta\rfloor}\) for \(x\ge0\). Then \(H_n\) converges in probability, locally uniformly on \((0,\infty)\) and in \(L^1(0,\infty)\), to
\[
 H(x)=k x-\log\big[k+1-(k+2)e^{-x}\big]\quad
 \text{if }x_{k+1}^*\le x\le x_k^*,\qquad k\ge0.
\tag{1}
\]
The two formulas at a shared endpoint agree. For every fixed compact subinterval of \((0,\infty)\) and fixed positive error, the failure probability is at most \(\exp(-c\sqrt n)\) for some \(c>0\); the same is true of a fixed \(L^1\) error. This is a uniform measure on **vectors**, not algebras. No pointwise claim at zero, law for the last nonzero degree, or lower-order enumeration is included.

## 1. Conditioning on the Macaulay breakpoints

Keep \(m=\lceil n^{5/12}\rceil\), \(m_0=\lceil(6n)^{1/3}\rceil\), and the late slopes, endpoints and residuals of the enumeration proof. Extend \(b_k\) by \(m\) above the last slope, and put \(x_k=\beta(b_k-m)\), \(k\ge1\). Its proof gives the strict gap
\[
 {\cal F}(z)\le C-\tfrac12\sum_{k\ge1}(z_k-x_k^*)^2
\tag{2}
\]
for every finite profile, and for each fixed prefix and endpoints it bounds the sum of weights \(e^{-\beta N}\) of all late residual choices by
\[
 \exp\left(\beta^{-1}\left[g(\beta m)+\lambda^{-1}
   \left(C-\tfrac12\|\lambda x-x^*\|_2^2\right)\right]\right),
 \qquad \lambda=1-m_0/(2m)\to1 .
\tag{3}
\]
Here \(N\) may include the fixed prefix or omit it, as dropping the prefix cost only enlarges the bound. There are \(\exp(o(1/\beta))\) prefix and endpoint choices at mass \(n\). To upper-bound any exact-mass count multiply its weighted count by \(e^{\beta n}=e^{C/\beta}\) and divide by \(L(n)=\exp((2C+o(1))/\beta)\). In particular (3) shows \(\|x-x^*\|_2\to0\) in probability with failure at any fixed tolerance exponentially small in \(1/\beta\). Indeed \(\|\lambda x-x^*\|_2\ge\lambda\|x-x^*\|_2-(1-\lambda)\|x^*\|_2\).

More generally, it suffices to show that for suitably close breakpoints a bad residual-profile event has conditional probability at most \(\exp(-c/\beta)\) in the unrestricted, weighted partition law of the enumeration proof. One then applies (3) without its nonnegative squared penalty, multiplies by this probability, and transfers to exact mass as above. The weight factors over the rectangle partitions and the zero-slope tail. We impose no artificial independence in the uniform exact-mass model itself.

## 2. Positive-slope rectangles

In a fixed positive plateau \(k\), write \(l=b_k-b_{k+1}\), \(A=b_{k+1}-k\), and let \(a_1\ge\cdots\ge a_l\ge0\) be its residuals, bounded by \(A\). Map them to the increasing \(l\)-subset \(s_j=j+a_{l+1-j}\) of \([1,A+l]\). Its Boltzmann weight \(e^{-\beta\sum a_i}\) is proportional to \(e^{-\beta\sum s_j}\). Thus this is exactly the law of independent Bernoulli variables at sites \(j\le A+l\) with probabilities
\[
 p_j=\frac{c_\beta e^{-\beta j}}{1+c_\beta e^{-\beta j}},
\]
conditioned on having \(l\) occupied sites, where the choice of \(c_\beta>0\) does not affect the conditional law. For endpoints close to \(x_k^*,x_{k+1}^*\), the values of \(\beta(A+l)\) and \(\beta l\) stay in fixed positive neighborhoods of \(x_k^*\) and \(y_k^*=x_k^*-x_{k+1}^*\), respectively, with \(\beta l/\beta(A+l)\) bounded away from zero and one. Choose \(c_\beta\) so the unconditional mean occupied count is \(l\); it exists by strict monotonicity and continuity. Uniform Riemann sums show that \(c_\beta\) tends, as endpoints tend to their ideal ones, to the unique \(c>0\) with
\[
 \int_0^{x_k^*}\frac{ce^{-u}}{1+ce^{-u}}\,du=y_k^* .
\]
This solution is \(c=1/k\), by integration, since \(e^{y_k^*}-1=2/[k(k+3)]\) and \(1-e^{-x_{k+1}^*}=2/(k+3)\). For fixed \(k\) in sufficiently small endpoint neighborhoods all parameters, probabilities and odds are bounded away from their degenerate limits.

For details on the conditioning cost, with \(N_0=A+l\) sites, the variance of the count \(S\) is at most \(N_0/4\), so some integer \(s\) within \(\sqrt{N_0}\) of its mean \(l\) has probability at least a constant times \(N_0^{-1/2}\). For adjacent counts in this interval, their probability ratio is between fixed positive constants uniformly in the parameters. Indeed these ratios are \(e_{j+1}(w)/e_j(w)\) with odds \(w\) bounded above and below, and
\[
 (j+1)e_{j+1}(w)
   =\sum_{|B|=j}\left(\prod_{i\in B}w_i\right)\sum_{i\notin B}w_i .
\]
The ratios are bounded by constants times \((N_0-j)/(j+1)\), which is bounded above and below in the stated interval. Hence \(\Pr(S=l)\ge\exp(-O(\sqrt{N_0}+\log N_0))=\exp(-o(1/\beta))\).

Hoeffding's inequality and a union bound over the \(N_0=O(1/\beta)\) endpoints give exponentially small failure, at every fixed error, for the scaled cumulative occupied counts to be uniformly close to their mean curve. This survives the conditioning just proved. By taking the endpoint neighborhoods sufficiently small the mean curves and support endpoints are uniformly close to those of the ideal density \(p(u)=e^{-u}/(k+e^{-u})\) on \([0,x_k^*]\). Its cumulative is strictly increasing with derivative bounded below there. Inverting the count estimate therefore makes the occupied positions uniformly close, after scaling, to the quantiles of that cumulative; for quantile levels near zero or the total, clip to the support endpoints. This clipping is harmless by the same derivative bound and convergence of both total and support.

At index \(i\) in the plateau, the residual uses increasing-order site number \(j=b_k-i\). If the scaled index is \(x=\beta i\) and the breakpoints are at their limits, the site's rescaled position \(u\) is thus determined by
\[
 \int_0^u\frac{e^{-v}}{k+e^{-v}}\,dv=x_k^*-x .
\]
Its rescaled residual is \(u-(x_k^*-x)\). Solving the equation gives \(-\log[k+1-(k+2)e^{-x}]\), the residual in (1). The rescaled base term \(\beta B_i(k)\) differs from \(k\beta i\) by \(O_k(\beta)\).

## 3. Zero-slope tail and uniformity

The tail is a partition with largest part at most \(b_1\). Under its Boltzmann law, the multiplicities \(M_j\) of its parts \(j\), \(1\le j\le b_1\), are independent geometric variables with mean \((e^{\beta j}-1)^{-1}\). For any fixed \(u_0>0\) and \(u\ge u_0\), the log moment generating functions of their centered values for \(j\ge u/\beta\) are bounded by \(D\theta^2\) for uniformly small \(|\theta|\), since \(e^{-\beta j}\le e^{-u_0}\). Chernoff's inequality and the union bound over height levels give exponential concentration of the scaled counts of parts of size at least \(u/\beta\), uniformly for \(u\) between \(u_0\) and the cap. As the cap tends to \(x_1^*=\log 3\), their means converge uniformly to
\[
 \int_u^{x_1^*}\frac{dv}{e^v-1}
  =\log\left(\frac{1-e^{-x_1^*}}{1-e^{-u}}\right).
\]
Inverting at horizontal tail offset \(x-x_1^*\) gives \(u=-\log(1-2e^{-x})\), the \(k=0\) case of (1). For horizontal \(x\) in a fixed bounded range this predicted height remains bounded away from zero, so \(u_0\) can be taken below the needed range. The endpoint \(x=x_1^*\) is approached from below the cap in the inversion; closeness there follows from the uniform count estimates and convergence of the cap.

For any compact \([\delta,M]\subset(0,\infty)\), only finitely many positive plateaus can intersect it if the breakpoints are sufficiently close in \(\ell^2\) (choose an ideal breakpoint below \(\delta/2\)). On each such plateau, the conditional residual estimates above hold uniformly in sufficiently small endpoint neighborhoods. At a shared boundary \(x_k^*\) the formula from either side gives \(k x_k^*\); both one-sided formulas are continuous up to that boundary, and adjacent rectangles' support and quantile endpoints converge as well. Hence misalignments of the actual and ideal boundaries that tend uniformly to zero do not affect the uniform estimate. More explicitly, on the actual portion of each fixed plateau project the scaled argument to its ideal interval: the displacement is at most the endpoint error, and the continuous quantile and base expressions give a uniform error tending to zero. This also handles the tail boundary. The smooth positive density estimates and the concentration constants can be fixed uniformly after choosing the small endpoint neighborhoods. Apply the transfer from §1 and then a finite union bound. Replacing \(\beta i\) by an argument with index \(\lfloor x/\beta\rfloor\) costs at most the modulus of continuity of \(H\) on a slightly larger compact interval.

## 4. Mass and \(L^1\) convergence

The predicted density carries the full scaled mass \(C\). To verify this directly, set \(d_k=\log((k+1)/k)\), so \(x_k^*=d_k+d_{k+1}\) and \(\sum_{k\ge1}y_k^*\log(k+1)=\sum_{k\ge1}x_k^*d_k\) by summation by parts. The latter is \(\frac12\sum_{k\ge1}(x_k^*)^2+\frac12(\log 2)^2\). The integral of the base terms \(kx\) over all positive-slope intervals is \(\frac12\sum_k (x_k^*)^2\). The residual integral on the \(k\)-plateau is
\[
 -y_k^*\log(k+1)+
 \operatorname{Li}_2((k+2)/(k+3))-\operatorname{Li}_2(k/(k+1)).
\]
This follows by integrating the logarithm in (1); the zero-tail integral is \(\operatorname{Li}_2(2/3)\). Telescoping the dilogarithms gives
\[
 \int_0^\infty H(x)\,dx
 =2\zeta(2)-\operatorname{Li}_2(1/2)-\tfrac12(\log 2)^2
 =\pi^2/4=C.
\]
Also \(\int_0^\infty H_n=\beta^2 n=C\) identically. Both functions are nonnegative. Given an \(L^1\) tolerance, take a compact interval carrying all but a small fraction of the limiting mass. The local uniform estimate makes the integral discrepancy on that interval small, and the total mass identity then bounds the sum of both masses off the interval by a small number. This yields the stated \(L^1\) estimate with exponential failure probability.
