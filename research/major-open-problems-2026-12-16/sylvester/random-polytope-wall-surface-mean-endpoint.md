# Different far-lower endpoints for the actual surface loss and its independent-edge limit

Retain the setting and notation of the [upper](random-polytope-wall-surface-mean-rate.md) and [lower](random-polytope-wall-surface-mean-lower-rate.md) mean-scale rate manuscripts. Let \(v_0,e_0\) be the number of vertices and edges of \(K\). Although the actual hull and the independent stationary two-wall block process \(S_T\) have the same pressures near zero and the same exact rates near the mean, their lower endpoints are different:
\[
 \lim_{x\downarrow0} I_-(x)=e_0,\qquad
 \lim_{x\downarrow0}\liminf_{n\to\infty}\frac1{\log n}\log\Pr(X_n<x\log n)
 =\lim_{x\downarrow0}\limsup_{n\to\infty}\frac1{\log n}\log\Pr(X_n<x\log n)
 =-v_0.                                                       \tag{27}
\]
The two actual statements hold in both sampling models. Equivalently for the far-negative pressures,
\[
 \lim_{\theta\to\infty}\Lambda(-\theta)=-e_0,\qquad
 \lim_{\theta\to\infty}\liminf_n\frac{\log\mathbb E e^{-\theta X_n}}{\log n}
 =\lim_{\theta\to\infty}\limsup_n\frac{\log\mathbb E e^{-\theta X_n}}{\log n}
 =-v_0 .                                                       \tag{28}
\]
In fact the actual pressure liminf is at least \(-v_0\) at every fixed \(\theta>0\). Since \(e_0\ge3v_0/2>v_0\), the ideal pressure cannot be the actual one for sufficiently large fixed negative arguments, and the ideal lower-tail rate is strictly different from the actual tail exponents for all sufficiently small \(x>0\). This does **not** claim existence of the actual rate at each such fixed \(x\), or locate the transition.

## 1. Killed Poisson running minima

Let a homogeneous Poisson process of intensity \(\lambda\,dx\,dz\) live on the first quadrant. The normalized running minimum at frontier \(x=2u\), \(u=a e^s\), is
\[
 R_s=2\lambda u \inf\{z:x\le2u\}.
\]
It is exponentially distributed with mean 1 at each deterministic \(s\). From a fixed start its deterministic drift is \(\dot R_s=R_s\); it jumps at rate \(R_s\) to \(U R_s\), where \(U\) is uniform on \((0,1)\). This follows by scanning the next axial strip: its rate of points below the current minimum \(z_*\) is \(2\lambda u z_*=R_s\), and the height below \(z_*\) is uniform. The same transition rule applies if the initial minimum is artificially decreased by independent previously available points. Conditional on the starting state \(r>0\) the process is nonexplosive, since \(R_s\le r e^s\) on bounded intervals.

Fix \(0<p<1\), \(b>0\), and \(f(r)=\max(r^{-p},b^{-p})\). The generator is
\[
 \mathcal Lf(r)=r f'(r)+r\int_0^1[f(ru)-f(r)]\,du .
\]
For \(r<b\), \(\mathcal Lf/f=-p+r p/(1-p)\). For \(r>b\), \(\mathcal Lf/f=b p/(1-p)\), by integrating only jumps into \(ru<b\). Consequently
\[
       (\mathcal L-t\min(r,b))f\le -p f
       \qquad\text{if }t\ge p/(1-p)+p/b.                     \tag{29}
\]
The derivative at \(b\) has no effect: deterministic arcs cross it in a time-null set and \(f\) is continuous and locally absolutely continuous. The exponential-weighted \(f\) is a nonnegative local supermartingale by the elementary drift+jump formula; stop on compact \(r\)-ranges, use nonexplosion and Fatou, and use \(f\ge b^{-p}\) at the terminal time. Thus for any admissible initial state,
\[
 \mathbb E\exp\!\left[-t\int_0^L\min(R_s,b)\,ds\right]
              \le b^p e^{-pL}\,\mathbb E f(R_0).             \tag{30}
\]
In particular the bound holds with an exponential initial state, whose \(p\)-negative moment is finite.

## 2. Endpoint cost of the independent ideal field

For every ideal half \(j=(v,F)\) choose a positive-measure compact set of visible projection planes on which both wall-ray support coefficients \(d_i(E)\) and the projection factor \(J(E,F)\) are bounded below. Such a set exists by taking the exposing direction in the relative interior of the normal cone of \(F\) and a plane not perpendicular to the axial edge. Every feasible relaxed combination in the ideal programme has at least half the weight on \(x\le2u\). Its cost is therefore bounded below by a positive constant times the pooled running minimum \(R_{j,s}\) of its two independent wall heights (normalizing by their combined intensity), with \(u=e^s\). In particular
\[
       S_T\ge \sum_j c_j\int_0^T\min(R_{j,s},b)\,ds
\]
for fixed \(c_j>0\), and these records are independent by half. Apply (30) for sufficiently large \(\theta\) depending on \(p\). There are \(2e_0\) halves and the pressure speed is \(2T\), so \(\Lambda(-\theta)\le-p e_0\).

Conversely, fix \(c>0\). In every half ask for one point with \(1/4<x<1/2\), \(0\le z\le c e^{-T}\), on a specified wall. Its probability is \(\exp(-T+O_c(1))\) independently by half. That point is feasible throughout \(u\in[1,e^T]\) and its normalized height is at most \(c\), in all angles. Thus \(S_T/(2T)\) can be forced below any fixed positive threshold with probability at least \(\exp(-2e_0 T+O_c(1))\), by taking \(c\) small. This gives \(I_-(x)\le e_0\) for all \(x>0\) and \(\Lambda(-\theta)\ge-e_0\) after taking \(c\downarrow0\) at fixed \(\theta\). Chernoff with (30) gives \(I_-(x)\ge p e_0-\theta x\) for each fixed sufficiently large \(\theta\) for \(p\). Taking \(x\downarrow0\), then \(p\uparrow1\), proves the ideal parts of (27)–(28).

## 3. Two edge records and one common radius per actual vertex

We first work in the Poisson model. At each vertex \(v\), choose two distinct incident edges and a positive-measure compact set of well-exposing planes for each, as in §2. Fix mutually disjoint small vertex neighborhoods \(D_v=\partial K\cap B(v,r_*)\), and for each chosen edge fix a narrow axial wedge within \(D_v\) where \(x>0,\ |z|\le \xi x\), in the coordinates of the upper-rate manuscript. Choose \(\xi>0\) sufficiently small so two chosen wedges at a vertex are disjoint, and the boundary inside each wedge lies in just the edge's two incident walls. For the latter, any wall through \(v\) not containing the edge satisfies \(|x|\le C|z|\); other walls stay away. A point outside a chosen wedge, but in \(D_v\), satisfies \(|z|\ge c_K|P-v|\) for that edge: for \(x\le0\) use \(x\ge-C_K|z|\), and for \(x>0\) use \( |z|>\xi x\).

Choose \(b_0>0\) so small that each chosen axial interval \(0<u\le b_0\) lies on the vertex's half-edge, and all points \(x\le2u,\ |z|\le c_*u\) are in \(D_v\) for a fixed \(c_*>0\), using \(x\ge-C_K|z|\). Let \(r_v\) be the nearest sampled distance to \(v\) among points of \(D_v\) (infinity if none). Let \(Z_j(u)\) be the minimum \(|z|\) of points in the chosen wedge with \(x\le2u\). There is a fixed \(c>0\) such that at every retained plane for that edge, the true radial value satisfies
\[
         H_n(E,u)\ge c\,n u\min(u,r_v,Z_j(u)),
                    \qquad 0<u\le b_0.                      \tag{31}
\]
Here is a direct proof. In a feasible combination the mean \(Y\) is 1, normalized cost is \(\overline D\), and (6) of the upper-rate paper gives \(\left|\overline{x/u}-1\right|\le C\overline D/(n u^2)\); its total negative axial part is likewise \(O(\overline D/(n u^2))\). If the cost exceeds a sufficiently small fixed multiple of \(nu^2\), (31) follows at once after decreasing \(c\). Otherwise at least one quarter of the total weight is on \(x\le2u\), since the total positive normalized axial moment is at most \(3/2\). Points in this part with \(|z|>c_*u\) have height at least \(c n u^2\). The rest are in \(D_v\); those outside the wedge have \(|z|\ge c_K r_v\) and those inside have \(|z|\ge Z_j(u)\). In all cases \(D\ge \beta n u|z|\) for the selected compact set of angles. This proves (31) by taking the infimum of the combination costs.

Use \(a=n^{-1/2}\log n\), \(T=\log(b_0/a)=\frac12\log n-O(\log\log n)\). Except on an exponentially small interior-ball failure, the radial identity holds with its weight \(1-\delta_n/2\ge 1/2\). Integrate (31) over \(u=a e^s\), \(0\le s\le T\), and the selected planes, summing over the \(2v_0\) chosen ends. The selected contributions are distinct half-edge radial pieces even when some angles overlap. On this event
\[
   X_n\ge c\sum_v \sum_{j\,\text{chosen at }v}
       \int_0^T n a e^s\min(a e^s,r_v,Z_j(a e^s))\,ds .    \tag{32}
\]
All summands grouped by \(v\) are functions of disjoint Poisson inputs \(D_v\), and hence independent. In the rest of the proof work with the unconditional expectation of the right-hand side; no independence from the good interior event is needed.

## 4. The vertex moment bound with radius bins

Fix a vertex and put \(t_0=1/(n a)\). If \(r_v\ge t_0\), use starting time \(s_0=0\). Otherwise partition by
\[
    r_v\in[r,e r),\quad r=t_0 e^{-k-1},\quad k=0,1,\ldots,
                    \qquad s_0=k+1 .
\]
The bin event is no point at radius \(<r\) and at least one point in its annulus, independent of all farther points; its probability is at most \(C n r^2\le C e^{-2k}\) by boundary area growth near a vertex. The union of bins with \(s_0\ge T\) has probability at most \(C e^{-2T}\) after changing the constant. In the other bins, for \(s_0\le s\le T\) we have \(n a e^s r_v\ge1\) and \(n(ae^s)^2\ge(\log n)^2\). The same inequalities hold in the first case \(r_v\ge t_0\).

Conditional on the bin event and its whole annular configuration, all wedge points outside the annulus and inner ball remain independent Poisson on disjoint wedges. The wall densities are bounded above, and \(dx\,dz\) is actual area in the axial and transverse coordinates on each incident wall. For each of these two wedges augment its two independent Poisson restrictions to full homogeneous upper-density quadrants, with pooled intensity \(\lambda=n c_1\) for a fixed \(c_1>0\) (increase it to cover all walls). The augmented processes at the two wedges can be independent of each other and of the annular configuration. Include the annulus points in that wedge as extra initial candidates for its running minimum; they may even be advertised at axial position zero, which can only lower the minima. In the case \(r_v\ge t_0\) use the same domination with no annular extra candidates. The normalized running minima of these enlarged processes, now started at \(u=a e^{s_0}\), are bounded above by \(2c_1 n u Z_j(u)\), and satisfy the transition rule of §1 after starting. Indeed homogeneous points beyond the starting frontier are unconditioned, and the conditional annulus points were all put into the initial state. Since both other factors of \(n u\min(u,r_v,Z_j(u))\) are at least 1 on this remainder, it is bounded below by a uniform constant times \(\min(R_{j,s-s_0},b)\) for a fixed \(b>0\). The two record evolutions are independent conditional on the annulus, up to their indicated initial states.

The product of the two expected \(f(R_{j,0})\)'s in (30), averaged over the annulus condition, is bounded uniformly in \(n\) and \(k\) for fixed \(p<1\). To check this, the artificial homogeneous initial minima alone have independent Exp(1) laws. In a bin, \(n a e^{s_0}r=1\), so a fixed annular point's normalized height is a fixed multiple of \(|z|/r\) on its wedge. Each initial \(f\)-value is bounded by a constant times 1, the homogeneous initial negative moment variable, and
\[
              \sum_{P\in\mathrm{annulus}\cap{\rm wedge}_j}(|z(P)|/r)^{-p}.
\]
On each annular wall the conditional normalized area integral of this weight is \(O_p(1)\): use polar coordinates about \(v\), radii between \(r\) and \(er\), and angular density bounded above. On an incident wall \(|z|=\rho|\sin\phi|\) and \(\int_0^{\xi'}\sin(\phi)^{-p}d\phi<\infty\). The annulus mass is bounded below by a constant times \(r^2\), so normalization is uniform. Given a nonempty annulus, its Poisson count has bounded first and second factorial moments uniformly, since its original intensity is \(O(nr^2)\le C\). Positions given the count are iid with the normalized annular density. When multiplying the two wedge sums, the same-point term is absent because the wedges are disjoint, so the two first negative moments and the second factorial count bound suffice; no moment of exponent \(2p\) at one point is needed. This proves the claimed product bound.

Apply (30) to both records with time length \(T-s_0\) and with \(t\) a fixed positive multiple of \(\theta\). Discarding the other nonnegative terms in (32), the conditional moment is at most \(C_p e^{-2p(T-s_0)}\) after averaging over the annulus. The first case \(r_v\ge t_0\) gives \(C_p e^{-2pT}\). Summing the other bins up to \(T\) costs at most
\[
  C_p e^{-2pT}\sum_{k\ge0}e^{-(2-2p)k}+C e^{-2T}\le C'_p e^{-2pT}.
\]
This covers one vertex. Taking the product over \(v\) using (32), and adding the negligible interior failure, proves
\[
   \limsup_n(\log n)^{-1}\log\mathbb E e^{-\theta X_n}\le-p v_0
                      \quad\text{for all }\theta\ge\theta(p). \tag{33}
\]
Some details of this comparison are essential: the annulus charge is quadratic in its radius; two disjoint edge wedges, not just one edge, are needed to match it, and shared annular points are kept in the initial record states instead of assumed independent or discarded. The arc on which the common radius could suppress both records is paid for by the bin probability.

For the other direction, forcing a sample within \(c x\log n/n\) of each vertex gives Hausdorff error at most that radius and contains a corresponding homothetic inner copy of \(K\), so \(X_n<x\log n\) when the fixed \(c\) is sufficiently small. The independent small vertex windows have Poisson means comparable to \((x\log n)^2/n\). Hence for every \(x>0\),
\(\liminf(\log n)^{-1}\log\Pr(X_n<x\log n)\ge-v_0\).
The same occupancy lower bound applies at fixed size by splitting samples into one independent group per vertex. Poisson-to-fixed independent count monotonicity as in the lower-rate paper transfers (33); no unavailable fixed-size independence between vertex inputs is asserted. For any fixed \(\theta>0\) the occupancy bound implies the true log moment liminf is at least \(-v_0-\theta x\) for all \(x>0\), hence at least \(-v_0\). Taking \(p\uparrow1\) in (33) gives the actual part of (28). Chernoff at the same fixed \(\theta(p)\), taking \(x\downarrow0\) before \(p\uparrow1\), gives the actual part of (27).

The same estimates also give the diagonal statement: if $x_n\downarrow0$ with $|\log x_n|=o(\log n)$, then $(\log n)^{-1}\log\Pr(X_n<x_n\log n)\to-v_0$ in both models. Likewise $x_T\downarrow0$ with $|\log x_T|=o(T)$ gives $(2T)^{-1}\log\Pr(S_T<2Tx_T)\to-e_0$. In each occupancy argument the extra logarithmic cost of the shrinking window is sublinear at the stated speed; the respective Chernoff bounds at fixed $\theta(p)$ still apply.

Thus the obstruction to globally identifying the actual mean-scale lower rate from the independent ideal block is quantitative, and is genuinely a shared-vertex effect. It is not a lack of a sufficiently strong coupling estimate. \(\square\)
