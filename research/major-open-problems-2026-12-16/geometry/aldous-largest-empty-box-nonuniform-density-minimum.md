# Largest empty boxes concentrate at a nondegenerate density minimum

*Research draft. Independently checked; no external peer review.*

Same package as the [rigorous Aldous H5 largest empty box law](aldous-largest-empty-box-gumbel-and-aspect-marks.md), but for a different sampling law. Aldous's H9 treats a nonuniform heuristic for **balls**, and §H15 cites Hall for the vacancy part; those are not this variable-aspect box theorem. Density-normalized maximal spacings for a fixed homothetic template also concern a different statistic. Here the box volume is unweighted.

Let \(f>0\) be a \(C^2\) probability density on \([0,1]^d\), \(d\ge2\), with unique global minimum at an interior point \(p\). Suppose \(H=D^2 f(p)\) is positive definite, and write \(f_* = f(p)\). Take a Poisson sample of mean \(n\) with density \(f\), or \(n\) independent samples. Let \(V_n\) be the largest volume of an interior-empty axis-parallel box, with center \(c_n\) and side lengths \(s_i\) for any maximizer. Put
\[
  K_f=\frac{f_*(2\pi f_*)^{d/2}}{(d-1)!\sqrt{\det H}},\qquad
  b_n=\log n+\left(3d-3-\frac d2\right)\log\log n+\log K_f .
\]
Then the following three coordinates converge jointly and independently:
\[
 \left(
 f_* nV_n-b_n,\quad
 \sqrt{\frac{\log n}{f_*}}\,H^{1/2}(c_n-p),\quad
 \left(\frac{-\log s_i}{\log(1/V_n)}\right)_{i=1}^d
 \right)
 \ \Longrightarrow\
 (\mathrm{Gumbel},\,N(0,I_d),\,\mathrm{Unif}(\Delta_{d-1})).
\tag{1}
\]
The Poisson sample also gives a marked Poisson upper process with intensity \(e^{-x}dx\) times the two mark probability laws. This proof assumes an interior nondegenerate minimum; it does not assert the same centering for minima on a face or for flat minima.

## 1. First moments, including all discarded boxes

Use the maximal facet-contact representation of the homogeneous proof. Put \(u=\prod s_i\), \(t=f_*nu\), and \(a=(b_n+x_0)/(f_*n)\) for any fixed \(x_0\). For a fully supported box the Mecke integrand now has support density \(\prod_{e=1}^{2d} f(z_e)\) integrated over the free tangential positions on the faces, and void weight \(\exp(-n\int_R f)\). For \(a\le u\le2a\) and all \(s_i\le n^{-\eta}\), \(0<\eta<1/d\), the support weight is \((1+o(1))f(c)^{2d}u^{2d-2}\), and \(n\int_R f=nu f(c)+o(1)\), uniformly. Indeed the largest positional discrepancy is \(O(n^{-\eta})\) and \(nu=O(\log n)\).

Use \(t=b_n+x\) and \(w=\sqrt{\log n/f_*}\,H^{1/2}(c-p)\). At fixed \(w,x\),
\[
 nu f(c)=b_n+x+\tfrac12|w|^2+o(1),\qquad
 dc=(f_*/\log n)^{d/2}(\det H)^{-1/2}dw .
\]
As in the homogeneous calculation the side-length measure is \(du\,(\log(1/u))^{d-1}/(d-1)!\) times the uniform measure of the log-side ratio. Also \(n^{2d}u^{2d-2}du=n f_*^{-(2d-1)}t^{2d-2}dt\). Since \(f(c)^{2d}\to f_*^{2d}\), the constants combine exactly to give limiting intensity
\[
               e^{-x}\,dx\,(2\pi)^{-d/2}e^{-|w|^2/2}\,dw
                       \,d\mathrm{Unif}_{\Delta_{d-1}},
\]
restricted for now to simplex coordinates at least \(\eta\). The restrictions on the cube placement disappear at these centers and vanishing side lengths.

For domination and removal of trimming use the global lower bound \(f(y)\ge f_*+c_0|y-p|^2\). It follows from positive definite \(H\) locally and uniqueness of the global minimum on the complement of a neighborhood. Every box of center \(c\) satisfies the exact quadratic average bound
\[
              \frac1u\int_R f\ \ge\
              f_*+c_0\left(|c-p|^2+\frac1{12}\sum_i s_i^2\right).
\tag{2}
\]
Consequently the center integral is at most \(C(nu)^{-d/2}\), after removing \(e^{-f_*nu}\). This controls unbounded Gaussian marks uniformly and proves that the mean for \(u>2a\) is \(o(1)\), using the untrimmed log-simplex volume. For \(a\le u\le2a\), a side longer than \(n^{-\eta}\) lies in a union of log-simplex strips whose total relative measure is \(O(\eta)\) as \(n\to\infty\), because \(\log(1/u)/\log n\to1\) uniformly. The same center bound and bounded support densities give \(O(\eta)\) for their expected number.

A boundary-supported box has the stronger uniform bound \(u^{-1}\int_R f\ge f_*+c_1\) for some \(c_1>0\). If its face in coordinate \(i\) is on the cube boundary 0, the contribution of that coordinate to (2) is \((s_i/2-p_i)^2+s_i^2/12\ge p_i^2/4\), by minimizing the quadratic over all \(s_i\); for the boundary 1 use \(1-p_i\). All coordinates of \(p\) lie strictly between 0 and 1. Thus the finite boundary-pattern integrals from the homogeneous proof, with bounded support densities and \(e^{-(f_*+c_1)nu}\), are \(o(1)\) despite the extra logarithmic density-minimum shift of the threshold. In particular their possible \(n\) polynomial prefactor in the earlier upper bound is beaten by this strictly stronger exponential rate.

## 2. Transfer the disjoint-tile Poisson proof

We give the precise changes to the intersecting-pair proof, because merely changing \(n\) in the one-box rate would not justify a Poisson limit. Under the first-box Mecke measure its contact coordinates are conditionally independent, with tangent densities on each face bounded above by \(\|f\|_\infty/f_*\) relative to uniform. Fresh contact factors in the second-box list are bounded by \(\|f\|_\infty n\) times their tangential elements. Thus every geometric count or sliver reduction of the three-case pairing argument still holds within fixed factors, including a perpendicular shared point's coordinate density. The additional void factor is bounded by
\[
                   e^{-n\int_{R'\setminus R}f}\le e^{-f_*n|R'\setminus R|}.
\]
In the comparable-aspect cases write \(D=|R\triangle R'|\). The same inequality \(|R'\setminus R|\ge D/2-(u-a)/2\) now gives first-box tilt \(e^{f_*n(u-a)/2}\), and exponential decay in the edge variables on scale \((f_*nu)^{-1}\). The tilted first-box measure has bounded total mass: by (2), its exponential factor is at most
\[
              e^{-f_*na} e^{-(f_*n/2)(u-a)}e^{-c_0nu|c-p|^2},
\]
so the integration width \(O(1/n)\) and the extra center factor \(O((nu)^{-d/2})\) exactly balance the new threshold. The far comparable pairs still cost \(e^{-c f_*na}\) times a fixed logarithmic power, and the close pairs still save \(O(1/(f_*na))\) by either a perpendicular share or the transverse sliver. In the very unequal-aspect case the pair's extra void is at most \(e^{-f_*na+2f_*na/\mathcal R}\); choosing the fixed ratio cutoff large in \(\eta\) makes the second exponential at most \(n^{d\eta/2}\). The conditional geometric factor is still at most \(C(1+na)^{2d}\mathcal R\) per band, with \(\mathcal R\le n^{1-d\eta}/(na)\). The shifted \(e^{-f_*na}\) differs from its homogeneous order only by a logarithmic power, and the power saving \(n^{-d\eta/2}\) still dominates. Summing all bands gives \(o(1)\). Hence the expected number of intersecting retained pairs tends to zero.

With independent Poisson restrictions to equal-size tiles of side order \(n^{-\eta/2}\) (independence does not require equal intensities), a trimmed box crosses the tile grid only on a set of center-placement volume \(O(n^{-\eta/2})\). Even dropping the Gaussian center saving in its expectation costs only \(O((\log n)^{d/2})\), so the crossing expectation tends to zero. Similarly the maximum tile mean is \(O(n^{-d\eta/2}(\log n)^{d/2})\). Disjoint-closure pairs have product intensity as before, and the intersecting pairs just proved are negligible. The law of small numbers in the independent tiles therefore yields the marked Poisson law on every retained window, and (2) allows \(\eta\downarrow0\). The product intensity gives (1) for Poisson samples.

For fixed count use the two Poisson concentrations at means \(n\pm n^{3/4}\) with a shared independent sequence of samples of density \(f\). The chosen smaller-count maximizing box has volume \(O(\log n/n)\) with high probability. Its probability of being hit by any of the \(O(n^{3/4})\) added sample points is \(o(1)\) by the uniform upper density bound. Thus it remains maximizing and every fixed-count maximizing box was also maximizing before addition. The Poisson marked upper limit rules out any asymptotically different mark among such maximizers, and both centerings and mark scales change by \(o(1)\). This proves the joint fixed-count assertion.