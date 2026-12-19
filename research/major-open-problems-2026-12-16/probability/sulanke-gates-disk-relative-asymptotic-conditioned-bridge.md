# Complete intersection in the disk: exact prefactor and conditional offset process

**Same package** as the [all-body Sulanke–Gates exponential-rate theorem](../stochastic-geometry/sulanke-gates-complete-intersection-all-planar-bodies.md). The complete-intersection event is the one considered by Sulanke (1965) and [Gates (1984)](https://doi.org/10.2307/3213651); [Schneider–Weil, §8.6 Note 11](https://www.math.u-szeged.hu/~kevei/tanitas/irodalom/Schneider%20%26%20Weil%20-%20Stochastic%20and%20Integral%20Geometry.pdf#page=376) describes their bounds, the Gates publisher abstract says upper and lower bounds for the integral, and [Martirosyan–Ohanyan](https://dspace.aua.am/xmlui/handle/123456789/2395) treat exact intersection-count formulas at \(n\le4\). Gates’s full text remained unavailable, so no firstness is asserted for the disk relative constant. The conditional process below is a separate conclusion from the probability.

Sample \(n\) independent motion-invariant lines conditioned to hit the unit disk, and let \(A_n\) be that every two intersect inside it. Write \(\alpha_1<\dots<\alpha_{2n}\) for the sorted angles of all their endpoints in \([0,2\pi)\). Conditionally on \(A_n\), the actual \(i\)-th chord in this list joins \(\alpha_i\) to \(\alpha_{i+n}\). Use its unwrapped normal angle and signed offset
\[
  \Theta_i=(\alpha_i+\alpha_{i+n})/2,\qquad
  P_i=\cos((\alpha_{i+n}-\alpha_i)/2),\qquad 1\le i\le n .
\]

**Theorem.** With the stated invariant-line normalization,
\[
 \mathbb P(A_n)\sim
    \frac{\pi^n n!}{(2n)!}\operatorname{sech}\!\left(\frac{\pi}{2\sqrt2}\right). \tag{1}
\]
Put \(t_i=i/(2n)\), and interpolate the two centered processes
\(\sqrt{2n}(\Theta_i-(2\pi t_i+\pi/2))\) and \(\sqrt{2n}P_i\) on \([0,1/2]\), extending constantly on the initial missing interpolation interval. Conditionally on \(A_n\) they converge jointly in \(C[0,1/2]^2\) to
\[
 \bigl(-\pi[B(t)+B(t+1/2)],\ \pi[B(t+1/2)-B(t)]\bigr), \tag{2}
\]
where the standard Brownian bridge \(B\) on \([0,1]\) is tilted by the probability density proportional to
\[
             \exp\left(-\frac{\pi^2}{2}\int_0^{1/2}[B(t+1/2)-B(t)]^2\,dt\right). \tag{3}
\]
In particular the limiting signed offset is centered Gaussian with antiperiodic endpoint relation \(P(1/2)=-P(0)\). As a covariance operator on the length-\(1/2\) interval, its eigenfunctions are sine and cosine at \(2(2j+1)\pi\), \(j\ge0\), each with eigenvalue \([\,2(2j+1)^2+1\,]^{-1}\).

## 1. Exact opposite pairing and density

Orient each sampled normal uniformly in \([0,2\pi)\) (equivalently, give an unoriented line an independent fair orientation). Its signed offset \(p\) is then independently uniform in \([-1,1]\), because the disk width is constant. The endpoints have an order along the directed chord, so put their angles \(\alpha,\beta\) with \(\beta-\alpha\) interpreted modulo \(2\pi\) in \((0,2\pi)\). Then \(\theta=(\alpha+\beta)/2\) modulo the proper choice of representative, \(p=\cos((\beta-\alpha)/2)\), and the absolute Jacobian from endpoint angles to \((\theta,p)\) is \(\frac12\sin((\beta-\alpha)/2)\). Thus relative to independent uniform endpoints the two-point density is
\[
             \frac{\pi}{2}\sin((\beta-\alpha)/2).
\]
The sine is unchanged if the order is reversed (with the angle difference again modulo \(2\pi\)); there is no further sign or factor of two.

For distinct endpoints, two chords cross precisely when their endpoint pairs alternate on the circle. Fix one chord. Every other crossing chord puts an endpoint on each of its two arcs, so this chord has exactly \(n-1\) endpoints strictly on each arc. Applying this to each chord proves that complete crossing requires the matching of opposite ranks \(i,i+n\). Conversely that matching has all pairs alternating. Under the uniform i.i.d. endpoint reference, the relative rank permutation of endpoint labels is uniform and independent of the order statistics; all \((2n-1)!!\) unlabelled matchings thus have equal probability (each has \(2^n n!\) assignments of ordered endpoint labels). Therefore if \(U_{(1)}<\dots<U_{(2n)}\) are the order statistics of \(2n\) independent \(U[0,1]\) variables,
\[
 \mathbb P(A_n)=
 \frac{(\pi/2)^n}{(2n-1)!!}\,\mathbb E W_n
 =\frac{\pi^n n!}{(2n)!}\,\mathbb E W_n,\qquad
 W_n=\prod_{i=1}^{n}\sin\!\bigl(\pi(U_{(i+n)}-U_{(i)})\bigr). \tag{4}
\]
More generally, conditional sorted angles have the law of \(2\pi U_{(i)}\) biased by \(W_n/\mathbb E W_n\). Ties and parallel coincidences are null in both sampling measures.

## 2. Functional Gaussian limit, tilt and determinant

For \(m=2n\), the uniform order-statistic bridge, interpolated at \(i/m\), satisfies \(\sqrt m(U_{(i)}-i/m)\Rightarrow-B(i/m)\) in the uniform topology. One may see it directly by taking the \(m+1\) spacings as normalized independent mean-one exponentials, using their partial-sum functional CLT, and expanding the denominator; the possible opposite sign is immaterial for a standard bridge. Let \(X(t)=B(t+1/2)-B(t)\). Uniform tightness of the order-statistic bridge makes the maximum sine argument displacement from \(\pi/2\) be \(O_{\mathbb P}(n^{-1/2})\), so the total fourth-order log-cosine remainder is \(o_{\mathbb P}(1)\). Riemann summation, jointly with the bridge, gives
\[
 \log W_n\ \Rightarrow\
             -\frac{\pi^2}{2}\int_0^{1/2}X(t)^2\,dt .
\]
Indeed each quadratic log term is \(-\pi^2 X(t_i)^2/(4n)\) at the limit scale, and the index mesh is \(1/(2n)\). Since \(0\le W_n\le1\), this joint convergence implies convergence of the expectations and of every bounded continuous bridge test under the tilt. The first-order expansions of the angle midpoint and signed cosine offset give (2); endpoint interpolation is harmless by uniform bridge convergence.

On \(0\le t,s\le 1/2\), the relative-increment covariance is \(K(t,s)=1/4-|t-s|\), obtained by subtracting the Brownian-bridge decrement \(1/4\) from the overlap length \(1/2-|t-s|\). As a function of \(t\), the kernel satisfies \(-\partial_t^2K(t,s)=2\delta_s\), with antiperiodic endpoint values and gradients for a.e. \(s\). Thus the operator has eigenvalues \(1/[2\pi^2(2j+1)^2]\), twice each, from the antiperiodic sine/cosine basis on length \(1/2\). The normalization of (3) is
\[
 \mathbb E e^{-(\pi^2/2)\|X\|_2^2}
   =\prod_{j=0}^\infty\left(1+\frac{1}{2(2j+1)^2}\right)^{-1}
   =\operatorname{sech}\!\left(\frac{\pi}{2\sqrt2}\right).
\]
Here each real Gaussian mode contributes the square root of the corresponding factor, and the last equality is the cosine product at imaginary argument. Multiplying each tilted covariance eigenvalue \(\lambda/(1+\pi^2\lambda)\) by \(\pi^2\) gives the offset eigenvalues in the theorem. Combining the determinant with (4) proves (1).
