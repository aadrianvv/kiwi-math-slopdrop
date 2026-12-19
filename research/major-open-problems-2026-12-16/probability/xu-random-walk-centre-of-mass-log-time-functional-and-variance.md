# The log-time perimeter process and its rare-jump variance obstruction

This is a same-package strengthening of the [Xu centre-of-mass hull theorem](xu-random-walk-centre-of-mass-hull-logarithmic-perimeter.md). Use its notation, assumptions \(\mathbb E\|X\|^p<\infty\) for some \(p>2\), \(a=\|\mu\|/2>0\), transverse variance \(\sigma^2>0\) and perimeter excess \(D_n=P_n-2\|G_n\|\). Write \(c=\sigma^2/(6\|\mu\|)\) for the [exact logarithmic coefficient](xu-random-walk-centre-of-mass-log-perimeter-exact-constant.md), and \(v=\int_{\mathbb R}\operatorname{Cov}(Y(0),Y(s))ds>0\) for the stationary field from the main theorem. Then
\[
 t\longmapsto
       \frac{D_{\lfloor n^t\rfloor}-ct\log n}{\sqrt{\log n}},
       \qquad 0\le t\le1,
 \quad\Rightarrow\quad
       \text{Brownian motion of variance rate }\frac{\sigma^4 v}{2a^2}.        \tag{1}
\]
Convergence holds in \(D[0,1]\) with its \(J_1\) topology, or in the uniform topology after linear interpolation at \(t=\log k/\log n\). It holds jointly with, and independently of, the full \(n\)-scale Donsker path of the original centred walk.

Nonetheless, for each fixed \(2<\alpha<3\), there are steps satisfying the same \(p>2\) assumption for which
\[
                         \operatorname{Var}(D_n)\ge c_\alpha n^{3-\alpha}
                                      \quad\text{for all sufficiently large }n. \tag{2}
\]
In particular even the scalar Gaussian limit need not reflect the actual variance on its own logarithmic scale. This is different from the [mere second-moment example](xu-random-walk-centre-of-mass-hull-finite-variance-boundary.md), in which the Gaussian limit with its canonical log centering itself fails.

## 1. Invariance principle for the log-time stationary score

Let \(Z(s)=Y(s)-\mathbb E Y(0)\). For \(T\to\infty\),
\[
                T^{-1/2}\int_0^{Tt} Z(s)\,ds
                         \ \Rightarrow\ \sqrt v\,B(t),\qquad 0\le t\le1.       \tag{3}
\]
We use the exponential \(L^q\) local-window approximation (6) of the main theorem, the uniform finite moments there, and exponential absolute regularity of its underlying two-dimensional OU process. We do **not** assume that an arbitrary functional of the full two-sided OU path remains strongly mixing.

For ordered times \(s_1\le s_2\le s_3\le s_4\), put \(g=\max_i(s_{i+1}-s_i)\). Their fourth joint cumulant, given by the fourfold product expectation minus the sum of the three covariance pair products since scores are centred, is bounded in absolute value by \(C e^{-c_0 g}\). For \(g\le1\) use the uniform moment bound. Otherwise truncate each score to a window of radius \(g/4\), centred at the expectation of the truncated score. Replacing the original variables in products of degree at most four costs \(O(e^{-c_0g})\) by Hölder and the \(L^q\) error. Split at a largest gap. The two sets of truncated windows are separated by \(g/2\), so couple their joint OU restrictions to independent restrictions of the same marginal laws with mismatch probability \(O(e^{-c_0g})\). The product expectation and the covariance pair products change by \(O(e^{-c_1g})\), by Hölder and uniform higher moments. In the independent split the joint cumulant is zero, whether the groups have sizes \(1+3\), \(2+2\), or \(3+1\). This proves the asserted bound.

The fourth moment of the integral over any interval of length \(h\ge1\) is therefore at most \(Ch^2\): integrating the cumulant contributes at most \(Ch\), since after choosing the first ordered time the largest gap controls one third of the sum of the three gaps. Each covariance pairing contributes \(O(h^2)\) by the exponentially integrable covariance. For \(h\le1\) Minkowski gives the bound \(Ch^4\). It follows that the fourth moments of increments of the normalized integral in (3) are bounded by \(C|t-u|^2\) uniformly in \(T\ge1\), so the processes are tight in \(C[0,1]\).

For the finite-dimensional distributions take any finite collection of adjacent disjoint intervals with endpoints fixed in normalized time. Trim \(C\log T\) at the ends of each interval in original time, losing \(o(\sqrt T)\) in \(L^2\) by integrability of the covariance. Truncate the scores on the remaining intervals to windows of radius \(c'\log T\), with \(c'\) large enough for the accumulated \(L^2\) approximation cost to be \(o(\sqrt T)\). Choose the trimming constant \(C>c'+1\), leaving diverging OU gaps, so all these intervals' truncated paths couple jointly to independent restrictions with error \(o(1)\). Each marginal then has the main theorem's additive scalar CLT by stationarity and its interval length tending to infinity. Thus the limits have independent Gaussian increments of variance rate \(v\), proving (3).

## 2. Uniform transfer and independence of both scales

The almost-sure identity (5) of the main theorem holds on one sample path simultaneously for all integer \(k\); its remainders for \(1\le k\le n\) are uniformly \(O(1+(\log\log n)^{3/2})\) a.s. (including finitely many small \(k\)'s in the random constant). Moreover \(0\le t\log n-\log\lfloor n^t\rfloor\le\log 2\). To replace the log endpoint uniformly in \(t\), dominate an integral of \(|Y|+|m|\) over any time interval of length at most one by the sum of two adjacent unit-block integrals. Over a time interval of length \(O(\log n)\), the maximum such integral is \(o_{\mathbb P}(\sqrt{\log n})\): use a union bound and any fixed moment \(q>2\), uniform by stationarity and Minkowski. Thus the process in (1) is uniformly \(o_{\mathbb P}(1)\) away from
\[
              \frac{\sigma^2}{a\sqrt{\log n}}
                          \int_{s_0}^{s_0+(t/2)\log n} Z(s)\,ds .
\]
Apply (3) with \(T=(\log n)/2\); the initial translate \(s_0\) is deterministic. The same approximation proves convergence for the linear interpolation, since its mesh is at most \(\log 2/\log n\) and the displayed continuous processes are tight.

For independence let \(k_n=\lfloor n\exp(-(\log n)^{1/4})\rfloor\) and freeze the original centered normalized process at \(t_n=\log k_n/\log n\) for all later times. This is measurable in the first \(k_n\) increments alone. The discrepancy on \([t_n,1]\) tends to zero uniformly in probability: in the pathwise approximation the nonnegative \(Y\) integral is bounded by the whole final time window, whose expected size is \(O((\log n)^{1/4})\), and the deterministic centering increment has the same order. Errors of the approximation are uniform and negligible. The \(n\)-scale centered walk with its first \(k_n\) centered increments erased is independent of the frozen process and differs from the original scaled path uniformly by at most \(R_{k_n}/\sqrt n=o_{\mathbb P}(1)\). Their independent marginals have the indicated limits; undoing both modifications preserves joint convergence and independence.

## 3. Rare large transverse steps

Let \(X_i=(2a,\xi_i)\) with \(\xi_i\) symmetric Pareto-tailed, say \(\mathbb P(\xi_i>x)=\frac12 x^{-\alpha}\) for \(x\ge1\), \(2<\alpha<3\). Fix a small \(\eta>0\) and a large \(A>2\eta\). For any integer \(j\in[n/3,n/2]\), require \(\xi_j>An\), and require every partial sum of the other transverse increments, skipping \(j\), to be at most \(\eta n\) in absolute value. The latter is independent of the designated jump and has probability \(1-O(1/n)\) by Kolmogorov's maximal inequality, since \(\mathbb E\xi_i^2<\infty\). Distinct designated-jump events are disjoint, since each non-designated increment then has magnitude at most \(2\eta n\). Their union has probability at least \(c n^{1-\alpha}\).

On the event at \(j\), the hull contains the triangle through \(0\),
\[
 G_{j-1}=(aj,U),\qquad G_n=(a(n+1),V),
 \quad |U|\le\eta n,\quad V\ge(A/2-\eta)n .
\]
Indeed the designated jump is carried in at least \(n/2\) partial sums entering \(G_n\), and all other partial sums have the required bound. Perimeter is monotone under containment of planar convex sets, by Cauchy's formula, and the triangle has the same evident perimeter by continuity even in a degenerate case. Therefore
\[
 \begin{split}
 D_n&\ge\|G_{j-1}\|+\|G_n-G_{j-1}\|-\|G_n\|\\
    &\ge aj-\eta n-\frac{a^2(n+1)^2}{2V}\ \ge c' n
 \end{split}
\]
with \(\eta<a/12\) and \(A\) large enough. This uses \(\sqrt{V^2+b^2}\le V+b^2/(2V)\) for \(V>0\). The main theorem gives \(\mathbb E D_n=O(\log n)\), and \(D_n\) has finite second moment for every \(n\) (the entire hull lies in a radius bounded by the drift and a finite-time maximum of the original walk). The contribution of the displayed event to \(\mathbb E(D_n-\mathbb E D_n)^2\) is at least \(c_\alpha n^{1-\alpha}n^2\). This proves (2). No matching variance upper bound or sharp moment threshold for variance convergence is asserted.
