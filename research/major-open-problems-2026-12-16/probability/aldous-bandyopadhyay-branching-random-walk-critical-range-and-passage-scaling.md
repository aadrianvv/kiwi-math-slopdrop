# Critical range and first-passage scaling in bounded branching random walks

**Source and scope.** Aldous–Bandyopadhyay, [*A survey of max-type recursive distributional equations* (2005), Open Problem 30(b)](https://www.stat.berkeley.edu/~aldous/Papers/me107.pdf#page=26), asks for the scaling of the range in Lemma 24 as the spatial speed approaches zero from below in families of offspring displacements. The theorem below gives a uniform relative tail equivalent and the limiting conditional first-discovery generation for bounded families at an interior double root, including the original binary model. It does not concern 30(a), or Galton–Watson mean approaching one. Fixed-law sharp range tails are prior: [Madaule, Theorem 1.5](https://arxiv.org/pdf/1606.03211#page=3) treats the critical boundary case, and [Chen–de Raphélis–Ma, Theorems 1.1–1.2 and §5.1](https://arxiv.org/pdf/2408.05538v2) treat fixed nonboundary laws (including marks of the global extremum). The [Neuman–Zheng near-critical regime](https://arxiv.org/abs/1907.02344) instead varies the offspring mean toward one with centered dispersal, and [Hou–Zhang](https://arxiv.org/abs/2508.15156) obtain a fixed offspring-subcritical tail and a finite-horizon transition. Neither treats these coalescing spatial roots at a supercritical limiting offspring mean. The contribution here is the uniform coalescing-root result and the first-discovery crossover, not the fixed-law equivalent.

## 1. Statement

Independently at each vertex draw a point multiset \(\mathcal L_\delta\) of child displacements \(\xi_i\), with at most \(B\) children and \(|\xi_i|\le B\), for \(\delta\ge0\). Suppose the point multisets converge weakly as \(\delta\downarrow0\) in the disjoint union of the compact multiset spaces for each child count. Write
\[
m_\delta(u)=\mathbb E\sum_i e^{u\xi_i}.
\]
Suppose \(u_0>0\), \(m_0(u_0)=1\), \(m'_0(u_0)=0\), and \(\sigma^2=m''_0(u_0)>0\). Assume \(m_\delta(u_\delta)<1\) for the minimizer \(u_\delta\) near \(u_0\) and \(\delta>0\) small. Weak convergence with bounded support gives convergence of all derivatives on compact \(u\)-intervals, and strict convexity near \(u_0\) gives \(u_\delta\to u_0\). Set \(\ell_\delta=-\log m_\delta(u_\delta)\). For \(\lambda\ge0\) small define the right root \(t_{\delta,\lambda}\ge u_\delta\) by \(m_\delta(t_{\delta,\lambda})=e^\lambda\); at \((0,0)\), set \(t_{0,0}=u_0\). It is uniquely defined on the right near \(u_0\). The root condition is spatial subcriticality: in particular \(\Pr(\exists |v|=n:S_v\ge-\epsilon n)\le e^{u_\delta\epsilon n}m_\delta(u_\delta)^n\), summable for a small fixed \(\epsilon>0\) at each \(\delta>0\). The limiting offspring mean is strictly greater than one by convexity and the interior nondegenerate minimum.

Use either of the following threshold conventions:
* The strict descending ladder heights of the critical tilted walk with step law \(\Pr(-\xi\in dy)=\mathbb E\sum_i e^{u_0\xi_i}\mathbf 1_{\{-\xi_i\in dy\}}\) are nonarithmetic, and \(x\) ranges over real values. For example, a nonzero absolutely continuous negative-increment component of that walk suffices.
* All displacements have a common lattice \(a\mathbb Z\), \(a>0\), the strict descending ladder heights of that critical tilted walk have span \(a\), and \(x\) ranges over \(a\mathbb Z\).

Let \(S_v\) be the displacement from the root to \(v\), \(R_\delta=\sup_v S_v\) including the root, and \(T_{\delta,x}=\inf\{|v|:S_v>x\}\), with \(\inf\emptyset=\infty\). There is \(c_0\in(0,1]\), depending on the critical law and threshold convention, such that in the unrestricted joint limit \(x\to\infty\), \((\delta,\lambda)\to(0,0)\),
\[
e^{t_{\delta,\lambda}x}\mathbb E[e^{-\lambda T_{\delta,x}};\ T_{\delta,x}<\infty]\longrightarrow c_0.                 \tag{1}
\]
In particular this gives the uniform equivalent \(c_0 e^{-t_{\delta,0}x}\) for the range tail. Since
\[
t_{\delta,\lambda}-u_\delta=(1+o(1))\frac{\sqrt{2(\ell_\delta+\lambda)}}{\sigma},                 \tag{2}
\]
the range crossover is \(e^{u_\delta x}\Pr(R_\delta>x)\to c_0e^{-\sqrt{2r}/\sigma}\) when \(x^2\ell_\delta\to r\in[0,\infty)\). One may replace \(u_\delta\) by \(u_0\) in this assertion whenever \(x|u_\delta-u_0|\to0\). In the same window,
\[
\mathbb E[e^{-sT_{\delta,x}/x^2}\mid R_\delta>x]\longrightarrow
\exp\!\left[-\frac{\sqrt{2(r+s)}-\sqrt{2r}}{\sigma}\right],\qquad s\ge0.               \tag{3}
\]
This is the first-passage time of level \(1\) by \(\sigma W_t+\sigma\sqrt{2r}\,t\) for standard Brownian motion \(W\). The equalities above use strict threshold crossing; changing that convention can change the lattice constant.

For example, on the full binary tree with independent \(\pm1\) steps and probability \(p\) of \(+1\), the spatial critical value is \(p_c=(2-\sqrt3)/4\), \(u_p=\tfrac12\log((1-p)/p)\), \(m_p(u_p)=4\sqrt{p(1-p)}\), \(\sigma=1\), and \(\ell_p\sim4\sqrt3(p_c-p)\). The critical tilted walk is simple symmetric with strict descending ladder height \(1\); take integer \(x\). In the window \(x^2(p_c-p)\to b<\infty\), \(u_p\) may be replaced by \(u_{p_c}\) and \(r=4\sqrt3\,b\).

## 2. First-line and stopped Green bounds

Abbreviate \(t=t_{\delta,\lambda}\). Under the tilted probability law on displacements
\[
p_{\delta,\lambda}(d\xi)=e^{-\lambda}\mathbb E\sum_i e^{t\xi_i}\mathbf 1_{\{\xi_i\in d\xi\}},
\]
let \(Y_n=x-\sum_{j=1}^n\xi_j\). Its mean step is \(-e^{-\lambda}m'_\delta(t)\), negative except at \((0,0)\), where the centered nondegenerate walk oscillates. Write \(\tau_L=\inf\{n:Y_n<L\}\); this is finite almost surely for each \(x\ge L\), and \(Y_{\tau_L}\ge L-B\).

For \(x\ge0\), let \(Z_x\) count the vertices which first cross \(x\) on their own genealogical line. Generation-by-generation first moment, and summation over the disjoint stopping times of the tilted walk, give
\[
\mathbb E\sum_{v\text{ first on line}} e^{-\lambda |v|}
=e^{-tx}\mathbb E_x^{\delta,\lambda} e^{tY_{\tau_0}}
\le e^{-tx}.                                                  \tag{4}
\]
Indeed the tilt factors along a line multiply to \(e^{t(x-Y_n)-\lambda n}\). The earliest hit is a member of this stopping line. Write
\(H_{\delta,\lambda}(x)=\mathbb E[e^{-\lambda T_{\delta,x}};T_{\delta,x}<\infty]\)
and \(V_{\delta,\lambda}(x)=e^{tx}H_{\delta,\lambda}(x)\). Below zero, \(H=1\). Bound (4) gives \(0\le V\le1\) everywhere. At criticality it also gives \(\mathbb E Z_x\ge e^{-u_0B}e^{-u_0x}\). Finite range follows from the \(\lambda=0\) bound.

For \(x\ge0\), condition on \(\mathcal L_\delta\) and let \(Q_i\) be the discounted first-hit variable in child \(i\) at threshold \(x-\xi_i\), set to zero on no hit. Then
\[
H_{\delta,\lambda}(x)=e^{-\lambda}\mathbb E\max_i Q_i,\qquad
V_{\delta,\lambda}(x)=\mathbb E_x^{\delta,\lambda}V_{\delta,\lambda}(Y_1)-D_{\delta,\lambda}(x),\quad
0\le D_{\delta,\lambda}(x)\le C e^{-t_{\delta,0}x}.            \tag{5}
\]
An empty maximum is zero. For the last bound, \(\sum_i Q_i-\max_iQ_i\le\sum_{i<j}\min(Q_i,Q_j)\). Given the child displacements, independence bounds the expectation of the minimum by \(H_{\delta,\lambda}(x-\xi_i)H_{\delta,0}(x-\xi_j)\). Bound (4), also valid as an upper bound for negative thresholds, and the normalization \(e^{tx}\) give (5).

Fix \(0<\eta<u_0/2\). The stopped potential
\[
w_L(y)=1-\exp[-\eta(y-L+B)],\quad y\ge L-B
\]
takes values in \([0,1]\). For \(y\ge L\) the drift of \(w_L\) under \(I-P\) is
\[
e^{-\eta(y-L+B)}(\mathbb E_{p_{\delta,\lambda}}e^{\eta\xi}-1)
\ \ge\ c_\eta e^{-\eta(y-L)}
\]
uniformly as \((\delta,\lambda)\to(0,0)\), because the critical law is centered and nondegenerate. Telescoping until \(\tau_L\wedge n\), dropping the nonnegative terminal value, and increasing \(n\) gives
\[
\sup_{x\ge L}\mathbb E_x^{\delta,\lambda}\sum_{j<\tau_L}e^{-\eta(Y_j-L)}\le C_\eta.
\]
Using (5) with this bound, \(\tau_L<\infty\), \(t_{\delta,0}\ge\eta\), and dominated convergence of the terminal \(V\), yields
\[
\sup_{x\ge L}|V_{\delta,\lambda}(x)-\mathbb E_x^{\delta,\lambda}V_{\delta,\lambda}(Y_{\tau_L})|
\le C e^{-\eta L}.                                             \tag{6}
\]
This is a relative error estimate after the right-root exponential normalization.

## 3. Critical constant and uniform transfer

At criticality the overshoot \(L-Y_{\tau_L}\) is the renewal excess of the strict descending ladder heights. These heights are positive, independent and identically distributed, with finite positive mean and bounded by \(B\). For real thresholds their nonarithmetic stationary excess limit is absolutely continuous, by the renewal excess theorem. For lattice \(x,L\) their excess law converges on the finite lattice support by lattice renewal, using strict crossing. At fixed \(L\) this gives convergence of the expectation in (6) at criticality: in the real case the bounded function \(V_{0,0}\) has at most countably many discontinuities, since \(H_{0,0}\) is monotone. By (6), the difference between limsup and liminf of \(V_{0,0}(x)\) is at most \(2Ce^{-\eta L}\) for every \(L>0\) (take lattice \(L\) if needed), so \(c_0=\lim_{x\to\infty}V_{0,0}(x)\) exists.

For positivity, count ordered pairs of distinct critical first-line hits by their last common ancestor. Its gap \(y=x-S_v\) is nonnegative, and, conditional on its displacements, the two distinct child branches have independent hit counts with expectations bounded by \(Ce^{-u_0y}\) each using (4) and \(|\xi_i|\le B\) (count one if the child has already crossed). The pair contribution per ancestor is at most \(Ce^{-2u_0y}\). Another generation-by-generation first moment over ancestors with no prior crossing, followed by the stopped Green bound at \(L=0\), shows
\[
\mathbb E Z_x^2\le \mathbb E Z_x+Ce^{-u_0x}\mathbb E_x^{0,0}\sum_{j<\tau_0} e^{-u_0Y_j}
\le C'e^{-u_0x}.
\]
Cauchy–Schwarz and the lower bound on \(\mathbb E Z_x\) imply \(V_{0,0}(x)\ge c>0\).

For each fixed threshold \(y>0\) at a continuity point of \(H_{0,0}\), or each fixed lattice threshold, \(H_{\delta,\lambda}(y)\to H_{0,0}(y)\). To see this, restrict to hits by generation \(n\). Finite-generation maxima converge weakly because the bounded multisets and independent finite trees converge; in the lattice case, use a threshold halfway to the next lattice point. For a real threshold, the open-event lower bound gives at least the critical finite-horizon probability, and the closed-event upper bound is at most \(\Pr(R_0\ge y)=H_{0,0}(y)\), even if the finite-horizon maximum has an atom. The finite-horizon discount lies between \(e^{-\lambda n}\) and one on a hit. For later hits, undiscounted first-line counting bounds their contribution by
\[
e^{-t_{\delta,0}y}\Pr_y^{\delta,0}(Y_j\ge0,\ 0\le j\le n).
\]
For each \(n\) the displayed closed event has limsup at most its critical probability, and centered oscillation makes that tend to zero as \(n\to\infty\). This establishes fixed-threshold convergence.

Now fix large \(L>B+1\). In the lattice case, there are only finitely many possible overshoot locations in \([L-B,L]\). In the real case, choose a finite continuity-point mesh also straddling both ends of that interval, with spacing at most \(h\). For \(a\le y\le b\) adjacent mesh points, monotonicity of \(H_{\delta,\lambda}\) gives
\[
e^{-th}V_{\delta,\lambda}(b)\le V_{\delta,\lambda}(y)\le e^{th}V_{\delta,\lambda}(a).
\]
The critical \(V_{0,0}\) is uniformly close to \(c_0\) above a sufficiently large threshold by its already proved convergence. Use fixed-threshold convergence at these mesh points and then let \(h\downarrow0\); the limsup as \((\delta,\lambda)\to(0,0)\) of the overshoot-window uniform error tends to zero as \(L\to\infty\). Thus (6) transfers \(c_0\) uniformly to all initial thresholds \(x\ge L\), proving (1).

Finally, Taylor expand \(\log m_\delta\) at \(u_\delta\). Its second derivative near \((0,u_0)\) tends to \(\sigma^2\); the first derivative at \(u_\delta\) vanishes. This gives (2). Apply (1) at \(\lambda=s/x^2\) and at \(\lambda=0\). The ratio tends to (3) by (2). The Brownian passage Laplace transform follows from the exponential martingale, or the bounded exponential solution of its one-dimensional killed generator equation. Its value at \(s=0\) is one, so convergence of Laplace transforms gives the stated conditional distributional convergence.
