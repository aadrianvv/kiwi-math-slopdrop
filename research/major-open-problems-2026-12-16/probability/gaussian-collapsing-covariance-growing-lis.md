# Growing LIS at collapsing Gaussian covariance: a critical order and a sparse equivalent

For the first \(n\) positions of a planar standard Gaussian walk with independent coordinates, let \(L_n\) be the longest subsequence whose successive increments satisfy \(|\Delta S^Y|\le e_n\Delta S^X\), for \(e_n>0\). This is ordinary coordinatewise LIS at correlation \((e_n^2-1)/(e_n^2+1)\), after replacing the two coordinates by \(e_n S^X\pm S^Y\) and scaling variances. Put
\[
             \mu_n=n e_n,\qquad D_n=\log_+(1/\mu_n).
\]
Use natural logarithms.

**Theorem.** Suppose \(\mu_n\) is bounded above and \(D_n=o(\log n)\). With absolute lower constant \(c>0\), for every fixed \(\eta>0\), with probability tending to one,
\[
  c\,\frac{\log n}{D_n+\log\log n}
         \ \le L_n\le\
        (1+\eta)\frac{\log n}{D_n+\frac32\log\log n}.                       \tag{1}
\]
If also \(D_n/\log\log n\to\infty\), then
\[
                             L_n\sim_{\mathbb P}\frac{\log n}{D_n}.        \tag{2}
\]
In particular at \(e_n\asymp n^{-1}\) the growing order is \(\log n/\log\log n\). No sharp multiplicative constant is claimed at that scale. The hypothesis \(D_n=o(\log n)\) is precisely the sparsity range here in which the right-hand scale of (1) diverges; the [fixed-length Cox companion](gaussian-collapsing-covariance-rare-chains-cox-limit.md) handles the separated polynomial thresholds beyond it.

**Inputs and scope.** Main [P5d](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md) is a fixed covariance exponent theorem, not uniform in this triangular array. Use the [spaced returns of the Cauchy endpoint proof](brownian-collapsing-cone-cauchy-lis-exponent.md) and the [real stable attraction theorem](one-dimensional-stable-domain-of-attraction-lis-exponent.md) only to find polynomially separated Brownian witness windows. For Gaussian sampled local-time estimation broadly, see [Jacod (1998), §1](https://numdam.org/item/AIHPB_1998__34_4_505_0.pdf); the conditional midpoint-density approximation needed here is proved directly in §3. [Aldous (1986), Theorem 1.8](https://doi.org/10.1007/BF00344721) is a rare lattice pair-repeat precursor to the fixed-length companion, not a growing chain theorem.

## 1. Upper bound with a typical horizontal range

Realize the rescaled walk by \(B_{i/n}=(X_{i/n},Y_{i/n})\) on a standard planar Brownian path. If its horizontal range is at most \(R\), the sum of the \(k-1\) positive horizontal gaps of a \(k\)-chain is at most \(R\), and their product is at most \((R/(k-1))^{k-1}\). For a specified \(k\)-tuple, conditional on \(X\) the successive vertical increments are independent Gaussians of variances \(g_i/n\), with integer time gaps \(g_i\). Hence for \(N_k\) the number of \(k\)-chains,
\[
 \mathbb E[N_k1_{\{\operatorname{range}(X)\le R\}}]
 \le \left(\frac{C e_n R}{k-1}\right)^{k-1}
           n\, n^{(k-1)/2}
          \sum_{\substack{g_1,\ldots,g_{k-1}\ge1\\\sum g_i\le n}}
                         \prod g_i^{-1/2}
 \le \frac{n(C\mu_n R/(k-1))^{k-1}}{\Gamma((k+1)/2)}.                     \tag{3}
\]
For the last bound, replace each gap \(g\) by the integral of \(x^{-1/2}\) on \([g-1,g]\), which is at least \(g^{-1/2}\). The product boxes lie in the continuous simplex \(\sum x_i\le n\); its integral is \(n^{(k-1)/2}\Gamma(1/2)^{k-1}/\Gamma((k+1)/2)\). The earliest observation has at most \(n\) choices.

With \(k\) just above the upper side of (1), \(k\to\infty\). Take \(R=\log(k+1)\), so the probability of a larger Brownian range tends to zero. The logarithm of (3) is at most
\[
       \log n-(k-1)D_n-\tfrac32 k\log k+o(k\log k)+O(D_n+\log k).
\]
Here bounded \(\mu_n\) allows the constant in an \(O(k)\) term to depend on its upper bound. Uniformly under \(D_n=o(\log n)\), if \(k\asymp \log n/(D_n+\frac32\log\log n)\), then
\[
 \frac{D_n+\frac32\log k}{D_n+\frac32\log\log n}\longrightarrow1:
\]
for \(D_n\le(\log\log n)^2\) the logarithms differ by \(O(\log\log\log n)\); otherwise \(D_n\) dominates either logarithm. This and Markov's inequality prove the upper bound. The \(O(1)\) integer rounding does not matter because the scale diverges (or use \(\eta/2\) before rounding).

## 2. Brownian windows with polynomial margins

Here and below \(k\to\infty\), at most a constant times \(\log n\). Split \([0,1]\) into \(k\) equal outer blocks, and in each fully subdivide into \(k^{12}\) cells of length \(k^{-13}\). In this proof the candidate deterministic windows are unions of two adjacent such cells in a single outer block. With probability tending to one, there exist \(k\) ordered, disjoint candidate windows \(J_1,\ldots,J_k\) and an interval \(U\) of levels of length at least \(2k^{-65}\) such that
\[
 \begin{split}
 \min_{t\in J_{j+1}} X_t-\max_{t\in J_j}X_t&\ge 4k^{-5},\\
 L^y(J_j)&\ge k^{-13}\qquad (y\in U,\quad 1\le j\le k).
 \end{split}                                                            \tag{4}
\]
The exponents in (4) are deliberately not optimized.

To check this, rescale one outer block, after subtracting its starting point, to unit Brownian time. At vertical level zero use the spaced returns of the Cauchy endpoint proof with spacing \(\delta=k^{-8}\) and \(M=\lfloor k^3\rfloor\) waits, including the zero stamp. Their waiting times have Laplace transform there; in particular the chance that the \(M\)-th stamp exceeds \(1/2\) is \(O(M\sqrt\delta)=O(k^{-1})\) by \(1-\mathbb E e^{-sT_M}\) at \(s=2\). The horizontal stamps rescaled by \(\sqrt\delta\) form a walk in the symmetric Cauchy domain without centering. Its first \(M+1\) positions have expected fixed-unit-gap LIS \(M^{\beta_{\rm Cau}+o(1)}\), where \(\beta_{\rm Cau}>1/2\). The standard prefix stopping tail (and Paley–Zygmund) gives an absolute positive probability of at least \(k\) stamps in horizontal order with consecutive gaps \(\ge k^{-4}\), since \(M^{\beta_{\rm Cau}+o(1)}/2>k\) for large \(k\). Intersection with the preceding time bound loses only \(O(k^{-1})\).

For every one of these \(M+1\) stamp candidates, the post-stamp interval of rescaled length \(r=k^{-12}\) has vertical local time at least \(k^{-12}\) simultaneously on \([-k^{-64},k^{-64}]\), except with probability \(o(1)\) for some candidate. Here are uniform estimates. For a fresh Brownian motion the local time at zero over unit time has the law of \(|G|\), \(G\) a standard normal, by the Brownian reflection/local-time identity. Its spatial \(1/4\)-Hölder seminorm on \([-1,1]\) has finite first moment: Tanaka, BDG, and the ordered time-integral density bound give \(\mathbb E|L_1^a-L_1^b|^8\le C|a-b|^4\) there. In detail the fourth moment of occupation time in \([a,b]\) is bounded by \(C|a-b|^4\), integrating the four Markov Gaussian densities bounded by constants times inverse square roots of the ordered time gaps, including the gap from zero. The bounded-variation terms of Tanaka contribute \(O(|a-b|^8)\). The first moment of the maximum of the dyadic adjacent increments at mesh \(2^{-j}\) is then \(O(2^{-3j/8})\); chaining and \(\sum_j 2^{j/4}2^{-3j/8}<\infty\) give the asserted seminorm moment. At any stamp, strong Markov and scaling give at zero a fresh \(k^{-6}|G|\); it is below \(2k^{-12}\) with probability \(O(k^{-6})\). The scaled unit-time Hölder seminorm exceeds \(k^5\) with probability \(O(k^{-5})\), and otherwise level variations over \([-k^{-64},k^{-64}]\) cost at most \(k^{-6}k^5(k^{-58})^{1/4}=k^{-15.5}\). A union bound over \(M+1\) stamps proves the simultaneous assertion. No independence of the stamp chain and these requirements is used. Continue the rescaled Brownian path past its unit block just for these probability bounds, or restrict to the candidates before \(1/2\).

Also the horizontal oscillation over any times within \(3r\) on the unit block is at most \(k^{-4}/16\) with probability tending to one, by a reflection-principle union bound over a mesh of size \(r\); the bound on failure is \(O(k^{12}e^{-c'k^4})\). Cover each chosen post-stamp interval of length \(r\) by two adjacent deterministic cells of length \(r\). They are inside the unit block since the stamps are at most \(1/2\), and disjoint since \(\delta\gg r\). Every cell point is within \(3r\) of its stamp; the horizontal gaps therefore persist. Returning to the original scale multiplies horizontal sizes and local times by \(k^{-1/2}\), and adds the starting vertical level to the interval of levels. The converted gaps exceed \(4k^{-5}\), the local time masses exceed \(k^{-13}\), and the interval contains one of length \(2k^{-65}\). The unit-block construction succeeds with uniformly positive probability. Its success can be defined using only the actual block when all needed stamps and windows are inside it. The \(k\) relative block paths are independent, so at least one succeeds with probability tending to one, yielding (4).

## 3. Exposing independent midpoint randomness

Condition on the even-index values of both Brownian coordinates. The odd-index midpoints between successive even times have, conditionally, independent Gaussian residuals in both coordinates, each of variance \(1/(2n)\), and means the arithmetic averages of the two neighboring even values. Use only those odd observations among the first \(n\) that have two such neighbors. For any deterministic candidate window \(J\), let
\[
     K_{n,J}(y)=\frac{2}{n}\sum_{I_i\subset J}p_{1/(2n)}(y-m_i),
        \qquad I_i=[2i/n,(2i+2)/n],\quad m_i=(Y_{2i/n}+Y_{(2i+2)/n})/2,
                                                                            \tag{5}
\]
where the sum uses exactly the even intervals with an eligible midpoint. Then
\[
                     \mathbb E\|K_{n,J}-L^\cdot(J)\|_{L^2(dy)}^2
                                    \le C n^{-1/4},                         \tag{6}
\]
uniformly over deterministic intervals \(J\subset[0,1]\).

For (6), the Fourier transforms are the sum of \(e^{iu m_i}e^{-u^2/(4n)}\) times \(2/n\), and \(\int_J e^{iuY_t}dt\), respectively. For \(|u|\le n^{1/4}\) their squared \(L^2(\mathbb P)\) difference is \(O(u^2/n+n^{-2})\): use Minkowski on the integral over each full interval, \(1-e^{-u^2/(4n)}\le C|u|/\sqrt n\), and \(\mathbb E|m_i-Y_t|^2\le C/n\) there. Missed endpoint lengths total \(O(1/n)\). For higher \(|u|\), each transform's expected squared norm is \(O(1/u^2)\). For the occupation integral this follows by integrating \(e^{-u^2|t-s|/2}\); for the sum, \(\operatorname{Var}(m_i-m_j)=(2|i-j|-1)/n\) for \(i\ne j\), so the pair sum is at most
\[
        C e^{-u^2/(2n)}\left(n^{-1}+\frac1n
                                   \sum_{d\ge1}e^{-u^2 d/(2n)}\right)
                        \le C/u^2.
\]
Integrating the two bounds and using Plancherel yields (6). In particular all \(O(k^{13})\) candidate windows satisfy the squared \(L^2\) error bound \(n^{-1/8}\) with probability tending to one, by Markov's inequality.

On the joint good event from (4) and (6), the windows from (4) have the following **even-skeleton-measurable** properties. Their horizontal midpoint means, for every eligible index in each full even interval, in consecutive windows are separated in order by at least \(4k^{-5}\). Also the set of levels \(y\) where every one of their \(K_{n,J_j}(y)\) exceeds \(k^{-13}/4\) has Lebesgue measure at least \(k^{-65}\): inside \(U\) any failures have total measure at most \(C k^{27}n^{-1/8}=o(k^{-65})\). These assessments depend only on the even means, not on the Brownian witness selection. Choose the lexicographically first tuple among time-ordered, pairwise disjoint candidate windows having both properties, whenever there is one. The conditional selection is thus independent of the still-unseen odd Gaussian residuals. Notice that (6) only needs integrated spatial accuracy, not a uniform local-time estimate at every lattice-mesh level.

## 4. Many bins and a full chain

Write \(b_n=\min(1,\mu_n)=e^{-D_n}\), and set \(w=n^{-1}b_n k^{-20}\). The even-skeleton good set of levels is open. Pack at least \(\lfloor k^{-65}/(16w)\rfloor\) disjoint bins of halfwidth \(w\) centered in that set, by a measurable greedy choice from a fixed enumeration of the rationals. A previous chosen center forbids at most \(4w\) of center measure, so there is always a rational in the remaining open good set until the required count is reached. The derivative of each Gaussian density in (5) is \(O(n)\) in supremum norm, hence each \(K_{n,J}\) is \(O(n)\)-Lipschitz. Therefore a bin about a good center has \(K_{n,J_j}(y)\ge k^{-13}/8\) throughout, for all selected windows. The sum of the conditional midpoint probabilities of hitting this bin in any one window is, by (5), at least \(c_1 n w k^{-13}=c_1 b_n k^{-33}\). Independent midpoint residuals within a window give probability at least \(c_2 b_n k^{-33}\) of one such hit.

For two disjoint bins, the hit events in a fixed window are nonpositively correlated. Indeed their joint miss probability is \(\prod_i(1-p_i-q_i)\le\prod_i(1-p_i)\prod_i(1-q_i)\), with \(p_i,q_i\) the two midpoint probabilities. Distinct windows use independent midpoint residuals. Thus indicators that a bin is hit in **all** \(k\) selected windows are also pairwise nonpositively correlated. If \(Z\) counts the successful bins, its conditional variance is at most its conditional mean, and on the good even skeleton
\[
              \mathbb E[Z\mid\text{even skeleton}]
                   \ge c_3\, n k^{-45} b_n^{k-1}(c_2 k^{-33})^k.            \tag{7}
\]
We can take all the odd horizontal residuals to have absolute value at most \(k^{-5}\) with probability tending to one by their normal tails and a union bound (uniformly conditional on the skeleton). Then actual successive horizontal gaps between the windows are at least \(2k^{-5}\). A successful bin supplies a point in each window and vertical differences at most \(2w\le 2 e_n k^{-5}\). It therefore gives a \(k\)-chain. This argument uses no independence between the event defining the good skeleton and the actual Brownian witnesses of §2; only the consequent even-skeleton properties are used in (7).

It follows that \(\Pr(L_n\ge k)\to1\) whenever \(k\to\infty\), \(k=O(\log n)\) and
\[
     \log n-(k-1)D_n-33k\log k-O(k+\log k)\ \longrightarrow\ +\infty
\]
with the absolute constants in (7). Indeed (7) tends to infinity, so conditional Chebyshev makes the probability of no full bin tend to zero. For (1), take \(k=\lfloor \log n/[100(D_n+\log\log n)]\rfloor\), then reduce the constant to absorb rounding. For (2), when \(D_n\gg\log\log n\), for any fixed \(0<\eta<1\) take \(k=\lfloor(1-\eta)\log n/D_n\rfloor\); the \(k\log k\) cost is \(o(\log n)\). The upper bound from (1) and arbitrary \(\eta\) give (2).
