# Exact prefactor of the near-degenerate critical Poisson moment in three dimensions

Use the notation of the [uniform Poisson critical pressure theorem](random-polytope-wall-surface-poisson-critical.md): \(K\subset\mathbb R^3\) is a full-dimensional polytope, \(A=\mathcal H^2(\partial K)\), \(\mu=A^{-1}\mathcal H^2|_{\partial K}\), \(Q_n\) is the hull of a Poisson sample of intensity \(n\mu\), \(X_n=n(A/2-V_2(Q_n))\), and \(\theta_0=2/A\). Set \(p_H=\mathcal H^2(H)/A\) for each facet \(H\).

**Theorem.** For every sufficiently small fixed \(\delta>0\),
\[
 \lim_{n\to\infty}\frac{1}{n^2}\mathbb E[e^{\theta_0X_n};V_2(Q_n)\le\delta]
 =C_K:=\frac12\left[1+
   \left(\frac{\cosh^2(\pi\sqrt7/2)}{4\pi^2}-1\right)
          \sum_H p_H^2\right].
 \tag{1}
\]
In particular, if the ideal pressure satisfies \(\Lambda(\theta_0)<2\), the entire critical moment is asymptotic to \(C_Kn^2\), by the decomposition already proved in the [critical pressure theorem](random-polytope-wall-surface-poisson-critical.md). This does not resolve its prefactor at \(\Lambda(\theta_0)=2\) or when \(\Lambda(\theta_0)>2\), and makes no fixed-size assertion.

## 1. Two-point Palm limit with all skinny hulls retained

For the small-\(V_2\) region, the proof of (4) in the critical pressure theorem gives the uniform bound \(C n^2e^{-\gamma ns}\) for the compensated bin \(s\le V_2<(1+\eta)s\) with \(V_2\le\delta\), for fixed \(C,\gamma,\eta>0\) and sufficiently small \(\delta\). Starting the geometric bins at \(s=T/n\), the normalized contribution from \(T<nV_2\le n\delta\) is bounded by
\[
  C\sum_{j\ge0}e^{-\gamma T(1+\eta)^j}
       \le \frac{Ce^{-\gamma T}}{1-e^{-\gamma\eta T}},
 \tag{2}
\]
uniformly in \(n\) and \(T>0\). Thus it is enough to first restrict to \(nV_2\le T\) for a fixed \(T>0\) and send \(T\to\infty\) after taking the limit.

Samples of size 0 or 1 contribute \(1+n=o(n^2)\). With at least two sample points there is a unique unordered farthest pair almost surely, by the non-atomic wall densities (any equal-distance condition upon revealing the last point gives a sphere or plane of zero wall measure, except a perpendicular bisector equal to a facet plane, which for distinct anchors both in \(K\) cannot happen). Use the two-point Mecke formula for this unique unordered pair. For fixed anchors \(x,y\), let \(W_{n,T}(x,y)\) be \(e^n\) times the expectation over an independent remaining Poisson process of \(e^{-\theta_0 nV_2}\) with the two indicators that \(nV_2\le T\) and that \(\{x,y\}\) is the unique farthest pair of the augmented hull's data. The normalized desired truncated expectation equals
\[
             \frac12\int W_{n,T}(x,y)\,d\mu(x)\,d\mu(y)+o(1).
 \tag{3}
\]
For \(L=|x-y|>0\), all allowed remaining points are in the tube of axial interval \([0,L]\) and transverse radius \(w=\min\{L,2T/(nL)\}\), by the farthest-pair constraint and the area of each anchored triangle. Each projected facet rectangle has area \(O(Lw)=O(T/n)\), uniformly in the pair. Consequently \(W_{n,T}\le \exp(C T)\) uniformly, by ignoring the tilt and using the requirement that the remaining process be entirely in these rectangles. Equivalently in the Janossy expansion the prefactor \(e^n\) cancels the Poisson empty factor and the total remaining tuple weight is bounded by \(\sum_m (C T)^m/m!\).

For \(\mu\otimes\mu\)-almost every pair the anchors are in relative interiors of facets. If the facets differ, the interior of \([x,y]\) is in \(\operatorname{int}K\); all walls other than the two anchor walls stay a positive distance from the closed segment. At an anchor wall the axial line is transverse. Hence points of that wall in the tube have axial location \(O_{x,y}(w)\) from the respective endpoint and lie in a disk of radius \(O_{x,y}(w)\). With the fixed pair and \(T\), the tube wall mass is \(O_{x,y,T}(n^{-2})\). The empty-remaining term in \(W_{n,T}\) is exactly 1 and the other terms are bounded in total by \(e^{O_{x,y,T}(1/n)}-1\). Its limit is therefore 1.

If the pair is in the same relative facet interior \(H\), the closed segment stays a positive distance from all other walls and from the edges of \(H\). On that facet use orthonormal coordinates \(s\) along the segment and \(u\) transverse, with \(x=(0,0)\), \(y=(L,0)\). Make the change \(t=s/L\), \(v=nLu/A\). Thus \(n\,d\mu=dt\,dv\), and if \(B_m\) is the planar hull of \((0,0),(1,0)\) and the \(m\) transformed points, \(nV_2=A|B_m|\) exactly. For fixed \(T\), the allowed transformed points lie in \([0,1]\times[-2T/A,2T/A]\) for all large \(n\); conversely this whole rectangle comes from points of \(H\) for all large \(n\). An allowed transformed tuple must satisfy \(|B_m|\le T/A\), which already bounds each \(|v_i|\le2T/A\) by the area of its base triangle. For almost every such tuple each nonanchor horizontal coordinate lies strictly between 0 and 1. Then every nonanchor original pair has axial separation strictly less than \(L\) and transverse separation \(O_{x,y,T}(n^{-1})\), so the anchored pair is the unique farthest for all large \(n\). Dominated convergence for each fixed \(m\) and then the uniformly summable tuple-volume bounds give
\[
 W_{n,T}(x,y)\ \longrightarrow\
 S_T:=\sum_{m\ge0}\frac1{m!}
     \int_{([0,1]\times\mathbb R)^m}e^{-2|B_m|}
                             \mathbf1_{\{|B_m|\le T/A\}}\,d\mathbf z .
\]
The two cases and the uniform bound permit passage to the integral in (3). Finally let \(T\to\infty\) using (2) and monotone convergence in \(S_T\). Writing \(S=\lim_T S_T\), the right side is \(\tfrac12[1+(S-1)\sum_Hp_H^2]\). In particular the two-sample contribution \(1/2\) is included once, not once for each half of a facet.

## 2. The exact universal strip partition function

The endpoints on the base chord imply that the upper hull depends only on the positive-height points, and the lower on the negative-height points. Indeed the hypograph of the upper concave envelope of the positive points and endpoints contains every negative point, and similarly for the lower envelope. The total area is the sum of the two one-sided areas. Splitting the tuple integral by the signs of its points, the factor \(1/m!\) becomes \(1/(m_+!m_-!)\) by the binomial multiplicity. Therefore \(S=S_+^2\), where \(S_+\) uses \([0,1]\times(0,\infty)\) and the same weight \(e^{-2|B_m|}\).

For \(k\) upper-hull vertices other than the two fixed endpoints, order their first coordinates \(0<x_1<\cdots<x_k<1\). They give a strictly concave piecewise-linear graph \(f\) with all \(k\) knots and endpoints of height zero; the exceptional position and collinearity events are null for the tuple Lebesgue measure. Given this ordered list, all other observations must lie under \(f\) and above the base. If there are \(j\) such points, choosing the labels of the ordered vertices gives \((j+k)!/j!\) possibilities; together with the original factor \(1/(j+k)!\), their integral contributes \(|f|^j/j!\), with \(|f|=\int_0^1f(x)\,dx\). Summing those points removes one area factor from \(e^{-2|f|}\), leaving \(e^{-|f|}\) integrated over the ordered vertex coordinates and their admissible heights. The case \(k=0\) contributes just the empty configuration.

Let \(r_i>0\) be the downward slope jump at \(x_i\). Then \(f(x)=\sum_i r_iG(x,x_i)\) where \(G(s,t)=\min(s,t)-st\) is the Dirichlet Green function of minus the second derivative on \([0,1]\). This maps the positive orthant bijectively to the admissible heights at the knots, and \(|f|=\sum_i r_ix_i(1-x_i)/2\). The height Jacobian is
\[
   \det(G(x_i,x_j))_{i,j=1}^k=\prod_{i=0}^k(x_{i+1}-x_i),
                \qquad x_0=0,\quad x_{k+1}=1 .
\]
In fact the \((k+1)\)-square matrix with entries \(\min(x_i,x_j)\) has this determinant by lower-triangular cumulative sums of the successive gaps; taking the Schur complement of its last diagonal entry \(1\) gives the displayed \(k\)-square matrix. Integrate \(r_i>0\) against the exponential weight. The resulting formula is
\[
 S_+=\sum_{k\ge0}2^k\!\int_{0<x_1<\cdots<x_k<1}
           \frac{\prod_{i=0}^k(x_{i+1}-x_i)}{\prod_{i=1}^k x_i(1-x_i)}
                                      \,dx_1\cdots dx_k .      \tag{4}
\]
For \(k\ge1\) the ratio is at most 1: cancel \(x_1\) and \(1-x_k\), and use \(x_{i+1}-x_i\le x_{i+1}(1-x_i)\) for every inner gap. Thus the series is finite and dominated termwise by \(2^k/k!\).

Replace the upper integration endpoint \(1\) and the terminal factor \(1-x_k\) in the **numerator only** by \(t\), and start the \(k=0\) term at \(u_0(t)=t\). This gives a continuous \(u(t)\) on \([0,1]\), dominated termwise by the terms of (4); \(u(1)=S_+\). Separating out the last knot gives the Volterra equation
\[
 u(t)=t+\int_0^t(t-x)\frac{2u(x)}{x(1-x)}\,dx .
\]
Near zero \(u(t)=t+O(t^2)\): for \(t<1\), dropping the first \(k\) numerator gaps against their respective \(x_i\) gives a termwise bound \(t[2t/(1-t)]^k/k!\). Thus for \(0<t<1\), \(u''=2u/[t(1-t)]\), with \(u(0)=0,u'(0)=1\). The Volterra equation determines a unique \(u(t)=O(t)\) near zero: a difference has supremum norm weighted by \(1/t\) on \([0,t_0]\) contracted by at most \(t_0/(1-t_0)<1\) for small \(t_0\). Ordinary ODE uniqueness extends to \((0,1)\).

Put \(v(t)=u(t)/t\). Its equation is \(t(1-t)v''+2(1-t)v'-2v=0\), with the solution analytic at zero of value one
\[
 v(t)={}_2F_1(a,\bar a;2;t), \qquad a=(1+i\sqrt7)/2.
\]
This solution satisfies the initial conditions for \(u\). By [Gauss summation](https://dlmf.nist.gov/15.4.E20), since \(2-a-\bar a=1\),
\[
 S_+=\frac1{|\Gamma(2-a)|^2}
   =\frac{\cosh(\pi\sqrt7/2)}{2\pi},
\]
using the gamma recurrence and [the absolute gamma value on \(\operatorname{Re}z=1/2\)](https://dlmf.nist.gov/5.4.E4). This proves (1). When \(\Lambda(\theta_0)<2\) the prior near-full term is \(n^{\Lambda(\theta_0)+o(1)}=o(n^2)\); its intermediate sector is negligible as already proved. Thus (1) is also the full critical prefactor in this regime. For the [regular hexagonal bipyramid of height six](random-polytope-wall-surface-poisson-critical-dominance.md), the twelve facets have equal masses, so the full coefficient is \(\tfrac12[1+(S-1)/12]\). \(\square\)

**Scope and prior check.** The new assertion is the explicit amplitude of the deficient sector, beyond its order \(n^2\). The two-point Mecke formula, planar Green matrix, and special-function sum are standard tools. A targeted search for an anchored-strip area partition function and critical boundary-polytope moments did not locate this coefficient; classical Poisson convex-chain results concern different area observables. The underlying surface-sampling and endpoint comparisons are those cited in the critical pressure theorem.