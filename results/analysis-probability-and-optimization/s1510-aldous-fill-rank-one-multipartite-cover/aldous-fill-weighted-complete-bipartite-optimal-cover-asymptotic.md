# Sharp stationary cover-time minimum in all product-weighted complete bipartite networks

Research proof, 19 December 2026.

[Aldous–Fill, *Reversible Markov Chains and Random Walks on Graphs*, Ch. 6 dated October 31, 1994, Open Problem 6.30](https://www.stat.berkeley.edu/~aldous/RWG/Book_Ralph/Ch6.S6.html) conjecture \(E_\pi C\ge(n-1)H_{n-1}\) for all finite irreducible reversible n-state chains, with one transition per step and the initial stationary state already visited. We answer affirmatively for **all sufficiently large** product-weighted complete bipartite networks, with arbitrary part sizes and arbitrary strictly positive vertex weights, and determine their sharp minimum to additive \(o(1)\). Holding conductances and general non-product edge weights are not covered, and there is no unrestricted conjecture claim.

For a split \(m+k=n\) with both parts nonempty, use conductance \(w_{ij}=a_i b_j>0\) across the cut, zero within the parts, and no holding. Then
\[
 \boxed{\quad \inf_{m+k=n,\ a_i,b_j>0} E_\pi C
        =(n-1)H_{n-1}+\tfrac12(\log n+\gamma)+o(1).\quad}               \tag{1}
\]
Uniform weights within each part minimize for every fixed split, for every n. A most balanced split attains (1) asymptotically (including odd n). In fact the unweighted splits asymptotically attaining this minimum to additive o(1) are exactly those with
\[
                           |m-k|=o(\sqrt n/\log n).                   \tag{2}
\]
For each even split \(m=k=r\ge2\), the strict comparison already holds at finite n, with gap at least \(1/2-1/[2(2r-1)]\).

**Priority.** The basic inequality for the uniform balanced split is already in [Aldous–Fill, Corollary 7.20](https://www.stat.berkeley.edu/users/aldous/RWG/book.pdf#page=254), by arc transitivity. [Goel, Hexagon 2612.00837v1, Theorems 1.1 and 1.5–1.7](https://hexagonmath.org/pdf/2612.00837v1) gives a sharp leading bound for all weighted chains, exact finite statements for trees, cycles, unicyclic graphs, rank-one cliques, and certain dense unweighted regular graphs and expanders. Dense regular results do not give this arbitrary weight and arbitrary part size bipartite class or (1). We do not claim new rank-one clique results; complete bipartite product weights are a different model (all same-part edges are forbidden). Preliminary primary searches for sharp bipartite stationary cover minima and the alternating coupon correction did not locate (1).

## 1. Exact reduction and fixed-split minimization

In stationarity the two parts have mass 1/2 each, and conditional on its part the starting vertex is drawn proportionally to its vertex weight. The chain alternates parts, making iid draws in each part, with the two sequences independent. Let \(D_m,D_k\) be the independent numbers of draws to collect all coupons of the respective parts, counting the first draw. If the starting part has size m then \(C=\max(2D_m-2,2D_k-1)\); the other starting part swaps them. For uniform probabilities within parts write \(M=\max(D_m,D_k)\). The same relation for arbitrary coupon probabilities is
\[
                        E_\pi C=2 EM-\tfrac32+\tfrac12\mathbb P(D_m=D_k).             \tag{3}
\]
The two maxima before averaging are each coordinatewise increasing. Uniform coupon probabilities stochastically minimize each draw count. Indeed average any two probabilities, conditioning on the positions of draws from the pair and on all other draws. With j≥1 pair draws, the chance both coupons appeared is \(1-x^j-(1-x)^j\), maximized at \(x=1/2\); with no pair draws it is zero. Average a largest and smallest probability repeatedly; the squared deviations from uniform strictly decrease by half their squared difference and converge to zero. This proves stochastic minimization of the draw count, and independence yields the assertion for the cover time. Thus the remainder of the proof can use uniform draws.

For the finite balanced assertion, with m=k=r, let u,v be the remaining coupon counts and \(s=u+v>0\). From current part A use the lower potential \(V_A=(2r-1)H_s+\phi(u,v)\), from B use \(V_B=(2r-1)H_s-\phi(u,v)\), with \(\phi=(u-v)/(2s)\). If s≥2, next from A a new coupon in B is found with probability v/r. In the one-step subsolution inequality \(V_A\le1+(v/r)V_B(u,v-1)+(1-v/r)V_B(u,v)\), cancel the harmonic terms to obtain
\[
 2\phi(u,v)+(v/r)[\phi(u,v-1)-\phi(u,v)]
     \le (u-v)/s+v/(rs).
\]
For v≥1 the bracket is \(u/[s(s-1)]\le1/s\); at v=0 the term vanishes. The B version is symmetric. At s=1 the actual remaining mean exceeds V by 1/2 in both phases: it is \(2r-1\) if the last coupon is in the next part and \(2r\) otherwise. Iterate the subsolution up to the first s=1, with truncation and bounded potential (mean finite by the coupon representation). At the initial counts \(r-1,r\) or \(r,r-1\), V is the benchmark minus \(1/[2(2r-1)]\). This proves the claimed finite strict gap.

## 2. Uniform second-order coupon estimate near a balanced split

Let \(r=n/2\) (temporarily real), \(d=(m-k)/n\) and \(b=d\log n\). This section assumes \(|b|\le B\) for any fixed B, uniformly over such splits. Define the continuous reference random variable Y by
\[
 P(Y\le t)=e^{-z_m(t)-z_k(t)},\qquad z_i(t)=i e^{-t/i}\quad(i=m,k;\ t\in\mathbb R).
\]
For the maximum M in (3) we will show
\[
 EM=EY+\tfrac12-\frac{\log n}{4\cosh^2 b}+O_B(1),                       \tag{4}
\]
where the bounded remainder tends to \(-\gamma/4\) whenever \(b\to0\). All statements are about the actual discrete coupon maximum, not a Poissonized replacement.

For an integer number \(\ell\ge0\) of draws, the exact inclusion–exclusion formula is
\[
 F_i(\ell)=P(D_i\le\ell)=\sum_{j=0}^i (-1)^j\binom ij(1-j/i)^\ell.
\]
We work first on the central range \(z_m(\ell)+z_k(\ell)\le2\log n,\ \ell\le10r\log n\). Both i's are comparable to r. For each i use the expansion in j described next to obtain
\[
 \begin{split}
 F_i(\ell)=e^{-z_i}\left[1-\frac{(\ell/i)(z_i^2-z_i)+z_i^2}{2i}\right]
                      +O_B(n^{-2}\log^K n)                           \tag{5}
 \end{split}
\]
for an absolute fixed power K.

Here are error details, needed because the alternating sum has large absolute terms at \(z_i\asymp\log n\). Terms \(j>100\log n\), in absolute value, are bounded by the matching tail of \(z_i^j/j!\), and contribute \(O(n^{-10})\) even after multiplication by any of the fixed-degree polynomials used below. This follows from the factorial bound and the geometric successive ratio eventually at most \(2/100\). For the remaining j, write
\[
 \binom ij(1-j/i)^\ell=\frac{z_i^j}{j!}
   \exp\left[\sum_{h=0}^{j-1}\log(1-h/i)+\ell(\log(1-j/i)+j/i)\right].
\]
Expand the exponent to third order in \(1/i\): the first coefficient is \(-[j(j-1)+(\ell/i) j^2]/2\), the second and third are fixed polynomials in \(j,\ell/i\), and the remainder is \(O(n^{-4}\log^{K_0} n)\). In the second term this uses the log through fourth power before multiplying by \(\ell\). Expanding the exponential to third order gives coefficients polynomial in \(j,\ell/i\), with the same type of remainder. Sum each polynomial against \((-z_i)^j/j!\) using \(\sum_j(j)_a(-z_i)^j/j!=(-z_i)^a e^{-z_i}\). The second- and third-order terms are consequently bounded by \(O(n^{-2}\log^{K_1} n)\), as their polynomials in \(z_i,\ell/i\) are multiplied by \(e^{-z_i}\). The absolute remainder summed over j is at most \(O(n^{-4}\log^{K_2}n)e^{z_i}\le O(n^{-2}\log^{K_2}n)\). This proves (5), with sufficient room to sum errors over \(O(n\log n)\) integers.

For \(\ell\le10r\log n\) outside the central range on the left, the probability of seeing all labels in an i-coupon experiment is at most \([1-(1-1/i)^\ell]^i\): conditioning one count to be positive makes that count larger stochastically, hence reduces the probability all of any designated others are present among the remaining throws. Apply this inequality repeatedly to the success events. Thus \(F_m(\ell)F_k(\ell)\le\exp[-(1-O_B(\log n/n))(z_m+z_k)]\le n^{-2+o(1)}\); the baseline \(e^{-z_m-z_k}\) is also negligible there, after summing. On the right both tails contribute \(o(1)\) after summing by the bounds \(P(D_i>\ell)\le z_i(\ell)\), \(1-e^{-z_m-z_k}\le z_m+z_k\) and geometric sums beyond \(10r\log n\). We may also extend the first-order correction sums from the central range to all nonnegative \(\ell\) at cost \(o(1)\). On the left this follows by bounding the correction polynomial of degree 2 times \(e^{-z_m-z_k}\) by a constant times \(e^{-(3/4)(z_m+z_k)}\), along with \(|\ell/i|=O(\log n)\), the \(O(1/n)\) prefactor and number of possible \(\ell\); on the right, geometric sums with the extra linear factor \(\ell/i\) still give \(o(1)\).

Multiplying (5), summing the discrete survival probabilities and using these bounds gives the baseline sum \(\sum_{\ell\ge0}P(Y>\ell)=EY+1/2+o(1)\), plus the correction
\[
 \sum_{\ell\ge0} e^{-z_m(\ell)-z_k(\ell)}
       \sum_{i=m,k}\frac{(\ell/i)(z_i(\ell)^2-z_i(\ell))+z_i(\ell)^2}{2i}+o(1).       \tag{6}
\]
For completeness, write \(x=t/r-\log n\), \(d_\pm=\pm d\). In this coordinate
\[
 z_\pm(x)=A_\pm e^{-x/(1+d_\pm)},\qquad
 A_\pm=\tfrac12(1+d_\pm)\exp\!\left[\frac{d_\pm}{1+d_\pm}\log n\right].
\]
On \(|b|\le B\), the \(A_\pm\)'s lie in a fixed positive compact interval and \(1/(1+d_\pm)\) near 1. The density of the x-coordinate of Y and its derivative have uniformly integrable absolute bounds, decaying exponentially as \(x\to+\infty\) and superexponentially as \(x\to-\infty\). Thus the t-density has derivative of L¹ norm \(O_B(1/r)\); integration over unit intervals gives mean rounding upwards \(1/2+O_B(1/r)\). The negative tail below \(t=0\) is superexponentially small in r (use \(P(Y\le t)\le e^{-n e^{-t/r}}\) by convexity as in §3), proving the baseline statement.

The same exponential and superexponential bounds, also for the first x-derivative of each integrand times \(1+|x|\), justify replacing each sum in (6) by a mesh \(1/r\) Riemann integral. A bound on the L¹ norm of the derivative bounds the mesh error by that norm times \(1/r\), and even after a \(\log n\) factor this is \(o(1)\). Extending the x lower limit \(-\log n\) to \(-\infty\) is harmless by the left decay. Separating \(\ell/i=(\log n+x)/(1+d_\pm)\) gives the correction
\[
 \frac{\log n}{2}\sum_{\pm}(1+d_\pm)^{-2}
   \int_{\mathbb R} e^{-z_+-z_-}(z_\pm^2-z_\pm)\,dx
 +\sum_\pm\frac1{2(1+d_\pm)}
   \int_{\mathbb R} e^{-z_+-z_-}\!\left[\frac{x(z_\pm^2-z_\pm)}{1+d_\pm}+z_\pm^2\right]dx
 +o(1).                                                                  \tag{7}
\]
The integrals are uniformly Lipschitz in the amplitudes and exponents on the indicated compact parameter box: differentiating gives at most fixed polynomial factors in \(z_+,z_-,x\), multiplied by the same uniform right-integrable and left-superexponential envelopes. In the term with \(\log n\), replace \(A_\pm\) by \(A_\pm^0=e^{\pm b}/2\) and \(d_\pm\) by 0. The error is \(O_B(|b|+b^2)\), since \(|d|=|b|/\log n\) and the difference in log amplitude is \(O_B((|b|+b^2)/\log n)\). For \(A=A_+^0+A_-^0=\cosh b\), substitution \(z=e^{-x}\) gives
\[
  \sum_\pm\int_{\mathbb R} e^{-Az}( (A_\pm^0)^2 z^2-A_\pm^0z)\,dx
             =\frac{\sum_\pm (A_\pm^0)^2}{A^2}-1=-\frac1{2\cosh^2 b}.
\]
The second term in (7) is bounded, and when \(b\to0\) its limit is
\[
 \int_0^\infty e^{-z}\big[-\log z\,(z/4-1/2)+z/4\big]\,dz=-\gamma/4
\]
by the first two gamma derivatives. This proves (4) and its stated constant. The same uniform cdf estimate or uniform bounded-density limit in x gives \(\sup_{\ell}P(D_i=\ell)=o(1)\) (adjacent grid points differ by \(1/r\) and tails are tight), hence the tie term in (3) is \(o(1)\), uniformly on \(|b|\le B\).

## 3. Global minimization over sizes

Convexity of \(i\mapsto i e^{-t/i}\) on \(i>0\) (second derivative \(t^2 i^{-3}e^{-t/i}\)) gives \(z_m+z_k\ge n e^{-t/r}\) for every real t. Thus \(EY\ge r(\log n+\gamma)\) by stochastic comparison with the shifted and scaled Gumbel of cdf \(e^{-n e^{-t/r}}\).

For \(|b|\le2\), one has more precisely
\[
                   c\,r b^2 \ \le\ EY-r(\log n+\gamma) \ \le\ C\,r b^2.            \tag{8}
\]
For the lower bound restrict the difference of the two cdfs to \(t/r-\log n\in[0,1]\). There \(t=r(\log n+O(1))\), \(m,k=r(1+O(1/\log n))\); Taylor's convexity gap, using the explicit second derivative throughout [m,k], is at least \(c (m-k)^2(\log n)^2/r^2=c' b^2\) for the z sum. On this interval all z's are bounded above, so the exponential cdf difference is at least a constant times the same gap. Integrate over its length r. For the upper bound write the cdf difference in x as in §2. It is an even function of d; its first d-derivative is zero at d=0. Over \(|d|\log n\le2\), its second d-derivative is bounded by \((\log n)^2\) times a fixed integrable envelope (differentiate \(A_\pm e^{-x/(1\pm d)}\) twice and use the polynomial factors \(1+|x|\) with the same exponential/superexponential bounds). Integrate Taylor's inequality and multiply by r; this is the upper bound.

If \(|b|>2\), the larger part size \(l\) alone gives \(E_\pi C\ge2lH_l-3/2\) by (3). Since \(2l-n>2n/\log n\) and \(2l\log(l/n)\ge -n\log2\), this exceeds \(n(\log n+\gamma)\) by order n for large n, using \(H_l=\log l+\gamma+O(1/l)\). Such splits cannot minimize.

For bounded b separated from zero, (8) gives the same order-n obstruction along any such subsequence, by (3)–(4). Thus every asymptotically minimizing sequence has \(b\to0\). Along these sequences combine (3), the constant in (4), and \(H_{n-1}=\log n+\gamma-1/(2n)+O(n^{-2})\). The excess over \((n-1)H_{n-1}+\tfrac12(\log n+\gamma)\) is
\[
        2\big(EY-r(\log n+\gamma)\big)
                    +\tfrac12\log n\,(1-\cosh^{-2}b)+o(1).
\]
Both displayed terms are nonnegative. They tend to zero precisely when \(r b^2\to0\), by (8) and the quadratic bound for \(1-\cosh^{-2}b\). This condition is (2), and includes the most balanced split for every n. This proves (1), the characterization (2), and the assertion that the Aldous–Fill inequality is strict in the entire product-weighted bipartite class for all sufficiently large n.