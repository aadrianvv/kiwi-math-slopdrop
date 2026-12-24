# Planar Brownian motion meets every \(C^{1,\alpha}\) curve, \(\alpha>1/2\), in zero length

Proof draft, 19 December 2026. A companion to [the finite-total-curvature result](morters-peres-brownian-trace-finite-total-curvature-null-intersections.md), using its excursion counting and covering argument. Such \(C^{1,\alpha}\) curves need not have finite total curvature.

**Theorem.** Almost surely the full planar Brownian trace has zero one-dimensional Hausdorff measure in common with every locally \(C^{1,\alpha}\) graph for every \(\alpha>1/2\), including graphs selected after seeing the path. More generally the same holds for a local sum of a DC function and a \(C^{1,\alpha}\) function with \(\alpha>1/2\), in either coordinate orientation. Thus it holds for every \(C^{1,\alpha}\) parametrized curve in this range. This is a regularity-restricted answer to the Lipschitz intersection question in [Mörters–Peres, *Brownian Motion* (2010), Selected Open Problems (2), printed p.384](https://www.mi.uni-koeln.de/~moerters/book/book.pdf#page=394), not an unrestricted Lipschitz or rectifiable statement.

## 1. Hölder regularity of a two-parameter weighted local time

Use independent standard one-dimensional Brownian motions \(X,Y\), fix \(T<\infty\), and normalize \(L_t^x(X)\) by the occupation-density formula. For every \(\beta<1/2\) the field
\[
 A_T(x,y)=\int_0^T 1_{\{Y_t\le y\}}\,d_tL_t^x(X)
\]
has a version locally jointly \(\beta\)-Hölder in \((x,y)\). On one event of probability one, for Lebesgue-a.e. \(x\) this version equals the defining Stieltjes integral for **all** real \(y\).

To prove the assertion, put \(A_{T,e}(x,y)=\int_0^T1_{\{Y_t\le y\}}p_e(X_t-x)\,dt\), for the one-dimensional normal density \(p_e\) of variance \(e\). At every deterministic \(x,y\), \(A_{T,e}(x,y)\to A_T(x,y)\) in probability as \(e\downarrow0\). For a continuous bounded function of \(Y_t\) instead of the indicator, this follows pathwise by the weighted occupation formula and continuity in \(x\) of the weighted local time; the latter follows by uniformly approximating the continuous time weight by step functions and using joint continuity of \(L_t^x\). To approximate \(1_{\{Y_t\le y\}}\), use a continuous step transition on \([y-h,y+h]\). Errors for the mollified field in expected absolute value are at most
\[
 C\int_0^T t^{-1/2}\min(1,h/\sqrt t)\,dt
 \le C_T h(1+|\log h|).
\]
Here \(X,Y\) are independent and \(\sup_x\mathbb E p_e(X_t-x)\le C/\sqrt t\). The same error bound for the Stieltjes field follows from independence and \(\mathbb E\,d_t L_t^x=p_t(x)\,dt\). This proves the claimed mollifier convergence.

For \(0<\gamma<1/2\) and integer \(p\ge1\),
\[
 \mathbb E|A_T(x,y)-A_T(x',y)|^{2p}\le C_{p,T,\gamma}|x-x'|^{2p\gamma}. \tag{1}
\]
Indeed conditional on \(Y\) the time weight is deterministic and bounded by 1. For the mollified field expand the even moment over ordered times and use Fourier inversion in each heat kernel. The absolute bound for each spatial difference factor is \(C|x-x'|^\gamma|\xi_i|^\gamma\). The joint Gaussian factor at \(0<t_1<\cdots<t_{2p}<T\) is
\[
 \exp\left[-\frac12\sum_{j=1}^{2p}(t_j-t_{j-1})
                     \left(\sum_{i=j}^{2p}\xi_i\right)^2\right],\qquad t_0=0.
\]
Writing \(u_j=\sum_{i=j}^{2p}\xi_i\) gives \(\xi_j=u_j-u_{j+1}\) and unit Jacobian. Expand the products using \(|u_j-u_{j+1}|^\gamma\le |u_j|^\gamma+|u_{j+1}|^\gamma\); each \(u_j\) receives at most two such factors. Independent Gaussian integrals then leave time-gap powers no worse than \((t_j-t_{j-1})^{-(1+2\gamma)/2}\) up to constants depending on \(T,p,\gamma\), which are integrable since \(\gamma<1/2\). The bounds are independent of \(e\) and the conditioned \(Y\) path. Fatou along a convergent subsequence gives (1).

For \(h>0\), the difference \(A_T(x,y+h)-A_T(x,y)\) is a positive occupation term with \(Y_t\) constrained to \((y,y+h]\). For the mollified fields the Markov densities at \(p\) successive times bound the integrand in its \(p\)-th moment by
\[
 \prod_{j=1}^p C(t_j-t_{j-1})^{-1/2}
           \min\{1,h/\sqrt{t_j-t_{j-1}}\}.
\]
This follows by backward conditioning in the ordered product: the \(X\) heat-kernel test has conditional expectation at most \(C/\sqrt{t_j-t_{j-1}}\), and \(Y\)'s interval test has conditional probability at most the indicated minimum. Integrate over ordered times, enlarging the time-gap simplex to \([0,T]^p\) for the nonnegative product. This yields a moment bound \(p![C_T h(1+|\log h|)]^p\) for small \(h\), and the passage to \(A_T\) is as in (1). Combining the two increment bounds and taking large even moments in the two-dimensional Kolmogorov theorem gives locally \(\beta\)-Hölder versions for every \(\beta<1/2\), consistently on increasing rectangles by agreement on countable dense subsets. For each rational \(y\), Fubini gives equality with the Stieltjes definition for almost every \(x\) simultaneously almost surely. For those \(x\), the Stieltjes definition is a right-continuous distribution function of \(y\), so equality extends from rational to all \(y\) by continuity of the version. The same \(x\)-moment argument with time weight 1 gives the usual \(\beta\)-Hölder regularity of \(L_T^x(X)\) if needed.

## 2. Uniform graph tube occupation

Fix compact support and norm bounds and an exponent \(1/2<\alpha\le1\). Initially take smooth graphs \(f=g+h\), where \(g,h\) have that compact support, one bounds \(\|g\|_\infty+\|g'\|_\infty+\int|g''|\), and one bounds \(\|h\|_\infty+\|h'\|_\infty+[h']_\alpha\). For the pure \(C^{1,\alpha}\) claim take \(g=0\). The graphs can be approximated in sup norm by nets of pairs, with accuracies \(\delta\) in each component and
\[
 \log N(\delta)\le C\delta^{-1/(1+\alpha)}(1+\log(1/\delta)).
\]
For \(g\) use the dyadic variation partition of the companion's §1; for \(h\) use piecewise affine interpolation on intervals of length proportional to \(\delta^{1/(1+\alpha)}\), where the \(C^{1,\alpha}\) interpolation error is \(O(\delta)\), then quantize values to mesh \(\delta\). Pick representatives from the respective smooth classes, use the union of nets as countable dense classes, and include all rational level shifts \(|a|\le2\). The extra shift parameter costs only logarithmic entropy.

Use the martingale of the companion's §2 for \(F=f-a\), stopped at \(T_H=T\wedge\inf\{t:\sup_x L_t^x(X)\ge H\}\). For two graph parameters within \(\delta\) in their shifted sup norm and within \(\delta\) in each component, separate the derivative difference into the two components. For the DC component, integration by parts gives \(\int|g'_1-g'_2|^2\le C\delta\); its bracket contribution is at most \(CH\delta\) by occupation. For the Hölder component,
\(\|h'_1-h'_2\|_\infty\le C\delta^{\alpha/(1+\alpha)}\): compare each derivative to its corresponding difference quotient at step \(\delta^{1/(1+\alpha)}\), using the derivative Hölder bound. The sign difference and its strip-occupation moments are unchanged from the companion. Thus the bracket has an \(e^{-p}\) upper tail at scale \(C(\delta\sqrt p+\delta^{2\alpha/(1+\alpha)})\), for fixed \(H,T\), and the martingale difference at scale
\[
 C\bigl(\sqrt\delta\,p^{3/4}+\delta^{\alpha/(1+\alpha)}p^{1/2}\bigr)
\]
with failure probability at most \(3e^{-p}\), by the same exponential martingale estimate. Chaining dyadic \(\delta\)-nets with \(p\asymp \delta^{-1/(1+\alpha)}(1+\log(1/\delta))\) is summable: the powers \(\frac12-\frac{3}{4(1+\alpha)}\) and \(\frac{\alpha-1/2}{1+\alpha}\) are both positive. As before identify net limits on the countable parameter set by the bracket first-moment bound and summable \(L^2\) errors, then let integer \(H\) exceed the actual path's local-time supremum. This bounds all Tanaka martingales uniformly on the countable set.

To control the Tanaka drift term without a variation bound on \(h'\), choose \(\beta<1/2\) with \(\alpha+\beta>1\). The weighted occupation formula, pathwise, gives
\[
 \int_0^T \operatorname{sgn}(Y_t-F(X_t)) f''(X_t)\,dt
  =\int f''(x)\left[L_T^x(X)-2A_T(x,F(x))\right]\,dx . \tag{2}
\]
Indeed the disintegration \(dt\) along \(X_t=x\) is \(dx\,d_tL_t^x\): validate on time intervals and spatial Borel sets by occupation, and extend the finite measure identity from countably many rectangles. This allows Borel, path-dependent time/space test functions on the resulting probability-one event. For almost every \(x\) the weighted Stieltjes distribution function equals the continuous version from §1 at all \(y\), so the equality set \(Y_t=F(x)\) has zero Stieltjes mass and the sign expression in (2) is exact. The bracketed function of \(x\) has a common \(C^\beta\) bound on the compact support for all graphs under consideration, by joint \(\beta\)-Hölder regularity and the uniform Lipschitz bound on \(F\). The \(g''\) integral is bounded by the \(L^1\) norm of \(g''\) times the uniform bound. For the \(h''\) integral use the Young bound for \(\int U(x)\,dh'(x)\), valid uniformly since \(\alpha+\beta>1\); for smooth \(h\) this is the displayed ordinary integral. Thus the drift terms, and hence the local times by Tanaka, are bounded uniformly on the countable graph/shift class.

The countable-rational-level and uniform-approximation argument of the companion's §2 now gives the identical tube bound \(\sup_f\int_0^T1_{\{|Y_t-f(X_t)|\le u\}}dt\le C_\omega u\) for all sufficiently small \(u>0\), simultaneously over the uniform closure of the class. Smooth cutoff and convolution approximate every local sum in the theorem on a compact interior patch with uniform enlarged bounds; convolution preserves both the derivative Hölder bound and the distributional second-derivative variation bound of the DC part. Rational exponents strictly between \(1/2\) and the graph's exponent suffice to keep the norm classes countable.

## 3. From tube occupation to zero length

Apply the companion's §§3–4 without a change of the testing rates: at sup-norm accuracy \(\epsilon\), take separated disks of radius \(\eta=\epsilon^{3/4}\) over a fixed parameter interval. On a tube-occupation cap event up to deterministic time \(T\) and an enclosing-disk exit before \(T\), the total number of interior excursions is at most \(C/\eta\) except with probability \(e^{-c/\eta}\), by the duration lower bound. On the outside exit-position skeleton with no interior durations, each such excursion hits its own radius-\(\epsilon\) target with conditional probability at most \(C/\log(\eta/\epsilon)\). Independent conditional excursions, the offset averaging, and the graph net then give the same summable bound. The entropy here is \(O(\epsilon^{-1/(1+\alpha)}(1+\log(1/\epsilon)))=o(\epsilon^{-3/4})\). Thus every graph in the class meets the full trace in zero length. Taking the two axes and countably many norm classes and stopped domains gives the simultaneous assertion. At all regular parameter points of a \(C^{1,\alpha}\) parametrized curve, a nonzero coordinate derivative writes a local \(C^{1,\alpha}\) graph by inversion; the derivative-zero parameter set has length-null image by the area formula.