# Hausdorff dimension of the exceptional transition parameters in van der Laan's work/repair model

In [van der Laan's work/repair example](https://doi.org/10.1017/S0269964811000039), work at probability-state \(x\) earns \(x\) and changes the state to \(ax\); repair earns zero and changes the state to \(bx+1-b\). Here \(0<a,b<1\). This companion uses the fixed-frequency formula in [the periodic-optimality proof](van-der-laan-work-repair-periodic-optimality.md); the rewards are **unchanged**, and the parameters being varied are the two transition coefficients, not a work bonus or prescribed feedback threshold.

**Theorem.** Let \(\mathcal E\subset(0,1)^2\) be the set of transition pairs \((a,b)\) for which no periodic open-loop word attains the optimum. Then
\[
 \dim_H\mathcal E=1.
\]
For every fixed \(b\in(0,1)\), its \(a\)-section has Hausdorff dimension zero and is uncountable. More generally, let \(\mathcal E^*\) be the complement of the open region where the unique optimal ratio is rational and both of its one-sided optimality inequalities are strict. Then \(\mathcal E\subseteq \mathcal E^*\), and on every compact rectangle in \((0,1)^2\), \(\mathcal E^*\) has upper box dimension at most one and each nonempty fixed-\(b\) section has upper box dimension zero. In particular stable rational periods occur in an open dense region of full planar measure. This does not assert a single stationary threshold model for all transition coefficients.

There are related typical-periodicity theorems for *prescribed* piecewise contractions (e.g. [Gaivão–Nogueira, *Dynamics of piecewise increasing contractions*](https://doi.org/10.1112/blms.12577)) and Hecke–Mahler descriptions of prescribed two-interval maps ([Laurent–Nogueira](https://doi.org/10.3934/jmd.2021002)). They do not supply the parameter-set estimate for the optimally selected frequency here. The independent work-bonus result is also different: its one-dimensional jump map varies the reward at fixed transition coefficients; the following argument instead gives geometry of the original two-transition plane.

## 1. Polynomial tests between rational breakpoints

Write \(m\) for the ratio of works to repairs, and write \(\ell_a\) for the continuous linear interpolation of \(a^k\) on the nonnegative integers. The fixed-frequency theorem gives a unique optimal \(m=m(a,b)>0\), finite, maximizing the function
\[
 G_{a,b}(m)=\frac{1-b}{1-a}\frac{N_{a,b}(m)}{1+m},
 \qquad
 N_{a,b}(m)=(1-b)\sum_{j\ge1}b^{j-1}\bigl(1-\ell_a(jm)\bigr).
\]
A rational \(m\) admits a periodic maximizing mechanical word. Conversely a finite period has rational ratio (or the zero-reward all-work/all-repair endpoints), so an irrational optimal ratio admits no periodic maximizer. The one-sided test at an interior maximum is
\[
 (1+m)N'_-(m)-N(m)\ge0\ge (1+m)N'_+(m)-N(m).
 \tag{1}
\]
The subscript \(a,b\) is omitted when these parameters are fixed. For a rational ratio the two expressions in (1) depend continuously on \(a,b\), by the uniformly convergent derivative series on compacts. Hence the strict regions in the theorem are open.

On any compact rectangle \(A\times B=[a_0,a_1]\times[b_0,b_1]\subset(0,1)^2\), all optimal ratios lie in the interior of some fixed compact interval \(I\subset(0,\infty)\). Indeed \(N(1)/(1+1)\) has a positive uniform lower bound by continuity, while \(N(m)/(1+m)\le(1+m)^{-1}\) near infinity and \(N(m)\le (1-a)m/(1-b)\) near zero.

For a point of differentiability in \(m\), set \(k_j=\lfloor jm\rfloor\). If \(jm\) is an integer and we want the left derivative, use \(k_j=jm-1\) for that \(j\), and otherwise the same floor. Both derivative expressions are
\[
 \frac{(1+m)N'_\pm(m)-N(m)}{1-a}
 =(1-b)\sum_{j\ge1}b^{j-1}
 \left[(j+k_j)a^{k_j}-\sum_{u=0}^{k_j-1}a^u\right].
 \tag{2}
\]
The empty sum is zero. To verify this, write \(jm=k_j+\theta_j\) (with \(\theta_j=1\) for the left endpoint convention) and use
\[
 \frac{1-\ell_a(jm)}{1-a}=\sum_{u<k_j}a^u+\theta_j a^{k_j},
 \qquad \ell'_a(jm)=-(1-a)a^{k_j}
\]
in the appropriate one-sided derivative, including the chain factor \(j\). The combination \((1+m)j-\theta_j=j+k_j\) eliminates the fractional part.

Truncate (2) at \(j=Q\). The \(O_I(Q^2)\) fractions \(k/j\) in \(I\) with \(1\le j\le Q\) partition \(I\) into at most \(O_I(Q^2)\) open cells. On a given cell the truncated expression is a fixed polynomial \(P(a,b)\) of total degree \(O_I(Q)\), since all the \(k_j\) are fixed there. At an internal breakpoint, take the adjacent cell on the side defining the derivative; when the breakpoint has denominator \(>Q\), there is no distinction for the truncation. The ratio bound is strictly inside \(I\), so either side is available. The omitted tail is bounded in absolute value by
\[
 \tau_Q=C_I (Q+1)b_1^Q
 \tag{3}
\]
uniformly over the compact parameter rectangle, from \(k_j=O_I(j)\) and \(0<a<1\).

At an irrational optimum, (1) has a single zero value. At a rational optimum outside a strict region at least one one-sided value is zero. Thus every point of \(\mathcal E^*\cap(A\times B)\) lies, for every \(Q\), in the union of cells' polynomial sublevel sets \(\{|P(a,b)|\le\tau_Q\}\).

## 2. Uniform sublevel intervals and the planar curve count

For fixed \(b\in B\), the polynomials \(a\mapsto P(a,b)\) for all cutoffs and cells form a uniformly bounded holomorphic family in a disk \(|a|<\rho\) with \(\rho>1\): choose \(b_1\rho^{\max I}<1\) and use the geometric majorant of the series in (2). The family is uniformly nonzero at a common point **outside** the compact interval \(A\) but inside the disk, since
\[
 P(1,b)=(1-b)\sum_{j=1}^Q j b^{j-1}\ge1-b_1>0.
 \tag{4}
\]
Consequently there exist \(J\ge1\) and \(c>0\), uniform over the entire family, such that at every \(a\in A\) some derivative of order \(0,\ldots,J\) has absolute value at least \(c\). Otherwise take polynomials and points at which increasingly many derivatives tend to zero. By compactness of \(A\), Montel's theorem and local uniform convergence of each derivative, a subsequential holomorphic limit would have all derivatives zero at one point, contradicting (4) by the identity theorem.

Cauchy's derivative bound now permits a fixed subdivision of \(A\) into finitely many small intervals. For each member of the family and each interval, choose the derivative order detected at its midpoint. On the whole interval that derivative has one sign and absolute value at least \(c/2\); if the order is zero the small sublevel set is empty. Otherwise, if its order is \(j\), Rolle's theorem gives at most \(j\) zeros of each of \(P-\tau,P+\tau\), so their sublevel set has a bounded number of interval components there. On a sublevel interval of length \(L\), use \(j+1\) equally spaced points in the interval: the absolute \(j\)-th finite difference is at most \(2^j\tau\), and is at least \((c/2)(L/j)^j\) by iterated integration of the signed derivative. Taking limits from within the interval gives
\[
 L\le C\tau^{1/j}\le C\tau^{1/J}\qquad(0<\tau<1).
\]
The number of subdivisions is uniform, so each full sublevel section in \(A\) has \(O(1)\) components, each of length \(O(\tau^{1/J})\), including intervals adjoining the ends. This proves the one-dimensional upper box bound by taking \(\tau=\tau_Q\) and the union over the \(O(Q^2)\) polynomials. In fact \(\delta_Q=\tau_Q^{1/J}\) tends to zero geometrically with bounded ratio between consecutive scales.

For the plane, every sublevel point in \(A\times B\) is within \(O(\delta_Q)\), along its \(a\)-coordinate section, of the vertical sides or of one of the curves \(P=\pm\tau_Q\) in the rectangle: take an endpoint of its sublevel component. These are zero sets of nonzero polynomials (by (4) for large \(Q\)) of degree \(D=O_I(Q)\). In any fixed bounded rectangle, a plane algebraic curve of degree \(D\) meets \(O(D/\delta+D^2)\) grid squares of side \(\delta\), using a translated and generically rotated grid if needed. Here is a short proof. Replace its equation by its squarefree part. Choose axes so that its squarefree factors have positive degree in the vertical coordinate. Translate the grid to avoid line components coinciding with grid lines. Each of \(O(\delta^{-1})\) lines meeting an enclosing box has at most \(D\) intersections, accounting for all squares with a boundary hit. Each remaining occupied square contains an entire compact component of the zero set: otherwise connectedness would force a point on its boundary. At the leftmost point of that component the vertical partial derivative vanishes (or the implicit function theorem would continue it further left). The squarefree polynomial and its vertical derivative have no common factor, so Bézout bounds these points by \(D(D-1)\). This also covers isolated points and singular components. Thus the thickened level sets and the sides have covers by \(O(D/\delta_Q+D^2+\delta_Q^{-1})\) balls of radius \(O(\delta_Q)\), by enlarging the covering squares.

Summing over \(O(Q^2)\) polynomials yields a cover of \(\mathcal E^*\cap(A\times B)\) by \(O(Q^3/\delta_Q+Q^4)\) balls at radius \(O(\delta_Q)\). This is upper box dimension at most one, since \(\delta_{Q+1}/\delta_Q\) is bounded away from zero and one eventually. Countable exhaustion by compact rectangles gives the Hausdorff upper bound one globally, and fixed-\(b\) upper exhaustion gives Hausdorff dimension zero for each full section. The strictly locked region is therefore of full measure and dense.

## 3. Sharpness and uncountability

For fixed \(b\), the unique maximizing \(m(a,b)\) is continuous in \(a\), by continuity of the objective and uniform local compactness of its maximizers established above. As \(a\uparrow1\), uniformly for \(m\) in any bounded interval,
\[
 \frac{N_{a,b}(m)}{1-a}\longrightarrow\frac{m}{1-b},
 \qquad
 G_{a,b}(m)\longrightarrow\frac{m}{1+m}.
\]
Indeed \((1-\ell_a(jm))/(1-a)\to jm\) uniformly in \(m\) on compacts for each \(j\), and is bounded by \(jm\) in the geometric series. This strict limiting increase implies \(m(a,b)\to+\infty\): a bounded subsequence of maximizers would lose to one larger fixed ratio for sufficiently large \(a\). By the intermediate value theorem, every sufficiently large real ratio is attained for this fixed \(b\). Thus the section of irrational optimizers is uncountable, and the projection of \(\mathcal E\) onto the \(b\) axis is all of \((0,1)\). This Lipschitz projection gives dimension at least one, proving the exact planar value.

The same continuity also shows that for each fixed \(b\) every sufficiently large rational ratio occurs on a strict open plateau in \(a\): pick values of \(a\) whose optimizers are on each side of that ratio. Strict concavity and the chord from the maximizing ratio imply that both expressions in (1) at the test ratio are negative when the maximizer is smaller, and positive when it is larger. Apply continuity to their average. Its zero lies strictly between them because the two one-sided derivative values at a positive rational ratio differ by a strictly positive slope jump. This last observation does not require monotonicity of \(m(a,b)\) in either transition parameter.
