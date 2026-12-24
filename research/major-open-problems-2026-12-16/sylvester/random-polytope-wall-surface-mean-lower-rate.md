# Exact lower mean-scale rates for three-dimensional polytopal boundary hulls

This extends [the positive-pressure manuscript](random-polytope-wall-surface-mean-rate.md), retaining all its notation and assumptions. Let \(S_T\) be its common-angle stationary block process, \(X_n=n(V_2(K)-V_2(Q_n))\), \(M=\log n\), and \(m=\mathbb E S_1/2\). There is \(\theta_*>0\) such that, in either sampling model,
\[
 \lim_{n\to\infty}M^{-1}\log\mathbb E e^{-\theta X_n}
    =\Lambda(-\theta):=\lim_{T\to\infty}(2T)^{-1}\log\mathbb E e^{-\theta S_T}
              \qquad(0<\theta<\theta_*).                         \tag{16}
\]
If \(m-\eta_*<x<m\) for some \(\eta_*>0\), then
\[
 \lim_{n\to\infty}M^{-1}\log\Pr(X_n<xM)
    =-I_-(x),\quad
 I_-(x)=\sup_{0<\theta<\theta_*}\{-\theta x-\Lambda(-\theta)\}>0. \tag{17}
\]
Here \(I_-\) is exactly the lower-tail rate of \(S_T/(2T)\) at speed \(2T\). Together the two manuscripts give a two-sided exact rate on a neighborhood of the mean. They still do not identify the full range of fixed mean-scale thresholds or an elementary formula for the pressure.

## 1. The left-outsider penalty

Use common deterministic cuts \(A=n^{-1/2+\delta}\), \(B=n^{-\delta}\), a large constant \(R\), and the core interval \([RA,B/R]\) and its rectangular two-wall samples (9) in the preceding manuscript. Put \(z_*=\Gamma M/(nRA)\), where \(\Gamma\) will be large. This section applies either to independent real core inputs, or to the independent homogeneous ideal pairs restricted to these same rectangles. In the ideal interpretation use intensity \(n\) times the fixed wall density, then rescale the heights by \(n\) as in the positive-pressure manuscript. The ideal case has no shear or nonincident walls.

On a log cell \([a_i,r_0a_i]\) meeting the core, use a single guard strip on one incident wall with \(x\in[a_i/2,3a_i/4]\), inside its core rectangle. Let \(G_i\) be \(C r_0 n a_i\) times its smallest normal distance, capped at \(L M\), with an empty strip giving this cap. Adjust starting partial cells by at most one fixed grid ratio. The strip stays inside \(x\in[A,B]\) for \(R\) large. Choose \(\Gamma\gg L\), so the probability that \(G_i\) is clipped is \(O(e^{-c LM})\). The guard depth is scaled so \(G_i\) bounds the normalized cost of its actual chosen point throughout the cell (when not clipped) in every retained angle. The constant \(c\) in the exponential tails is uniform in the retained angle margin \(\beta\): the strip intensity up to the cap is at least a constant times normalized height, and \(d_i(E)\le1\). There are fixed color classes within which these guards are independent for each half. All guards are decreasing under point insertion, including their clipped values.

For this half let
\[
  h_j=n R A \min\{|z|:x<A,\ |z|\le z_*,\ \text{point outside the core}\},
\]
with value \(+\infty\) for no point. The region defining it is disjoint from all core domains, by the common cuts and (10) of the positive-pressure manuscript; it requires only useful zones on each half. For any \(0<t\le1\),
\[
                     \Pr(h_j<t)\le Ct .                       \tag{18}
\]
Indeed the intensity in these axial and normal ranges is at most \(C t/R+C t^2/(nR^2 A^2)\), using (6) and the nonincident-wall area bound. The ideal model is the same without the latter term. Independence holds jointly between all \(h_j\) and the core inputs; different \(h_j\) need not be independent.

A left outsider has potentially cheap height on cell \(i\) only if
\[
                   G_i\ge c_\beta h_j r_0^i                   \tag{19}
\]
for a fixed \(c_\beta>0\), when indices start at the first core cell. The factor \(c_\beta\) includes the angular margin and the constant height multiple in the replacement argument below; the factor \(r_0^i\) is \(a_i/(RA)\) up to a fixed factor. Set
\[
         D_{\rm left}=\sum_j\sum_i C G_i
                           {\bf1}_{\{G_i\ge c_\beta h_j r_0^i\}} .
\]
This covers all retained angles and the log integration within a cell (all angular weights and cell lengths are bounded). For \(t>0\) sufficiently small independently of \(\beta\), the conditional log moment in one half is bounded by
\[
 \log\mathbb E[e^{t D_{{\rm left},j}}\mid h_j]
 \le C t\sum_{i\ge0}e^{-c c_\beta h_j r_0^i}
 \le C' t(1+|\log h_j|_++|\log c_\beta|).                      \tag{20}
\]
Use the independent residue colors with Hölder, and \(\mathbb E[(e^{t C G_i}-1){\bf1}_{G_i\ge y}]\le C't e^{-c'y}\), from their common exponential envelope (valid including clipping). The convention for \(h_j=\infty\) is zero penalty. The geometric sum bound follows by splitting where \(c_\beta h_j r_0^i\) first exceeds one, then using a uniformly summable tail. Hölder across the finitely many halves and (18) show \(\mathbb E e^{t D_{\rm left}}\le C_\beta(t)\) uniformly in \(n\) for small \(t\). No independence of the \(h_j\)'s is used. Importantly, the coefficient of \(|\log h_j|_+\) and hence the permitted \(t\) are independent of \(\beta\).

If \(Z\) is any decreasing function of the core inputs alone, the Poisson association inequality, conditionally on all \(h_j\), gives
\[
       \mathbb E[e^{-t' Z} e^{tD_{\rm left}}]
          \le C_\beta(t)\,\mathbb E e^{-t'Z} \quad(t'\ge0).     \tag{21}
\]
Indeed \(e^{-t'Z}\) is increasing and \(e^{tD_{\rm left}}\) decreasing in the core configuration, as (19)'s expression increases with the decreasing guard depth \(G_i\). Then integrate the independent outsider inputs. This is a moment bound under the actual tilted law, not an assertion that the rare-corner error is superexponentially small in probability.

## 2. Deterministic high-point replacement

For all uses below restrict to the good event where the selected core guards are present and unclipped. Its complement has probability \(O(M e^{-c L M})\), with rate as large as desired by increasing \(L\). Consider a convex combination of normalized cost at most \(C_0M\), with mean actual \(Y=1\) or with the indicated ideal relaxed mean. First discard all points \(x>B\) and renormalize; their mass is \(O(1/R)\) using (6) (in the ideal case just nonnegative \(x\)). This increases cost and mean \(x/u\) by a factor at most \(1+O(1/R)\) and an additive \(o(1)\). A total negative axial part of any such combination is \(O_\beta(M/(nu^2))=o(1)\) by (6). From now on the high-point operation is done among \(x\le B\).

At a cell outside (19), every remaining point outside the rectangle has normalized height at least \(K G_i\), for a sufficiently large absolute constant \(K\). Indeed \(z>z_*\) gives height at least \(\beta\Gamma M\), and those with \(x<A\) and smaller \(z\) are covered by (19); points of a nonincident wall cannot have \(x\ge A,\ |z|\le z_*\). There is a core guard of height at most \(G_i\) and \(x/u\le 3/4\). Remove all the remaining outside points, of total weight \(w\), and put weight \(v=\min(1,K w)\) on that guard, scaling the surviving weights by \((1-v)/(1-w)\) if \(w<1\). They do not increase and the removed high cost pays for the guard. If the total surviving normalized axial moment before this operation is at most \(q'\), where \(q'\ge0.85\), the new mean is at most \(q'\): for \(w<1/K\),
\[
   \frac{1-Kw}{1-w}q'+\frac34Kw
        =q'+w\left(\frac34K-\frac{K-1}{1-w}q'\right)\le q'
\]
for a fixed large \(K\), and for \(w\ge1/K\) just use the guard. The bound on the surviving moment uses the previous bound on total mean plus the \(o(1)\) total negative axial part. Thus, with a small slack in the target axial mean, outside high points are removed at no further cost. In (19) we may choose \(c_\beta\) correspondingly small; this does not change the uniform moment-parameter threshold. At a bad left cell, the core comparison score is at most the guard bound \(G_i\) (with clipping if needed), so \(D_{\rm left}\) pays the entire one-sided discrepancy there. This is why only the minimum useful outsider depth around each half is needed, even if a single outsider influences many cells.

## 3. Negative log-pressure comparison

For the **upper bound** on the negative exponential moment, take the decreasing core statistic \(Z\) defined by the exact geometric weights integrated over retained planes and core cells, using the relaxed rectangle programme, mean \(x\le(1+\gamma)u\), and normalized heights at \(n u\) (not \(n(1+\gamma)u\)). Cap the integrated *pointwise* score at \(C_0M\). On the good radial and guard events,
\[
       X_n\ge (1-o(1))(1-C/R)Z-D_{\rm left}.                 \tag{22}
\]
If the actual score is already above the cap the inequality is automatic. Otherwise apply §2 to an actual near-minimizer: first remove right weight, then replace highs; the corrected mean \(x/u\le1+\gamma\) if \(R\gg1/\gamma\) and \(n\) is large. Losing a bad cell is covered by \(D_{\rm left}\), and the radial area factor is \(1-o(1)\). For deterministic inequalities with the \(o(1)\) use the good Hausdorff event and bound it by any fixed sufficiently small slack for large \(n\). In the expectation the exceptional sets cost at most their probability because \(e^{-\theta X_n}\le1\). Inequality (21) reduces the main expectation to the negative moment of this core. Couple its actual rectangles as subsets of the homogeneous upper density rectangles with intensity \(n(1+\epsilon)g_i(v)\), so the actual core increasing exponential is bounded above by the latter. Extend independently to the ideal full quadrant; adding points decreases the relaxed cost, and rescaling \(z\) by \(1+\epsilon\) and setting \(u'=(1+\gamma)u\) accounts for all deterministic factors. The cap can be ignored on ideal outcomes whose full scores throughout the core are at most \(C_0M\), of complement \(O(M e^{-c C_0M})\) by the full ideal guards. For the upper moment bound this exceptional term is again at most its probability. Thus up to those arbitrarily fast exponentially decaying errors and the bounded prefactor (21), the upper bound is the negative moment of \(S_{T_n,\beta}\) at \(\theta(1-o(1))(1-C/R)/[(1+\epsilon)(1+\gamma)]\). Here \(T_n=(1/2-2\delta)M-O_R(1)\) for each half.

For the **lower bound**, use the actual upper core statistic from §3 of the positive-pressure manuscript, now with deterministic cuts. It is the decreasing rectangle programme with mean \(x\le(1-\gamma)u\) and cap \(C_0M\), and it bounds the piece of actual surface loss from above on the good events up to \(o(M)\) by the cheap right-anchor repair. From the same mean-scale geometry, all omitted pieces are bounded on those good events by a decreasing variable \(D_{\rm out}\) with
\[
             \mathbb E D_{\rm out}
                 \le C(\delta+\omega_\beta)M
                                  +O_{\beta,R}(\log M+1).      \tag{23}
\]
Use the two real strip guards over the complement of the core (including its overlapping seams), the local endpoint masses in (7), and \(C\omega_\beta nU_n\) for omitted angles. Use monotone clipped strip minima (empty strips give the cap, not zero) so that \(D_{\rm out}\) is genuinely decreasing on all outcomes; the real estimate needs only those whose guards have not reached the cap. The discarded event probability is \(O(M e^{-c L M})+O(e^{-c_\beta M^2})\) plus the cheap-anchor failure, and can be neglected relative to the small negative moments, which have a Jensen lower bound \(e^{-C_\theta M}\). The strip failure probability statement and the expectation estimate follow because at the lowest \(a\ge u_0\), \(L M=o(n c_\beta a^2)\). Inequality (23) is just the total log length \(O(\delta M+\log R+\log M)\) and the bounded per-cell means. By association of the two increasing exponentials,
\[
  \mathbb E e^{-\theta(Z+D_{\rm out})}
                \ge \mathbb E e^{-\theta Z}\,\exp[-\theta\mathbb E D_{\rm out}].
                                                               \tag{24}
\]
No independence at the seams is required for this sign.

It remains to lower-bound this core negative moment with a full ideal negative moment. Couple the actual rectangles to contain the homogeneous lower-density rectangles with intensity \(n(1-\epsilon)g_i(v)\) and define the corresponding ideal restricted capped statistic \(Z_{\rm res}\) with the same mean constraint \(x\le(1-\gamma)u\). Then \(Z\le Z_{\rm res}\). Compare \(Z_{\rm res}\) to the full relaxed ideal programme at \(u'=(1-4\gamma)u\), choosing \(0<\gamma<1/100\). Now the procedure in §2 proves, on the good ideal core guard event,
\[
 Z_{\rm res}\le \frac{1+C\gamma}{1-\epsilon}S_{T_n,\beta}
                                      +D_{\rm left}.           \tag{25}
\]
In fact first remove right weight \(O(1/R)\), leaving mean \(x/u\le1-3\gamma\) for \(R\) sufficiently large. At a good left cell replace high points with the strip guard using \(q'=1-3\gamma\ge0.85\), as in §2, producing a feasible combination for the \(1-\gamma\) constraint. The ratio \(u/u'\) and the far-right weight cause the displayed multiplicative cost, with \(1-\epsilon\) rescaling the density of the ideal field. If the full normalized ideal cost is already above \(C_0M\), use the cap; if a left hit matters the guard pays for the whole cell. This uses the outside process only through the ideal \(h_j\), independent of the restricted core. Rearranging (25), applying (21) to \(Z_{\rm res}\), and paying the negligible good-guard failure gives
\[
 \mathbb E \exp\!\left[-\frac{\theta(1+C\gamma)}{1-\epsilon}S_{T_n,\beta}\right]
      \le C_\beta(\theta)\mathbb E e^{-\theta Z_{\rm res}} + e^{-K M},
                                                               \tag{26}
\]
where \(K\) can be arbitrarily large by the order of the fixed parameters. This is the opposite-side comparison needed for negative pressure; simply conditioning the outsiders absent would not justify (26).

For both moment bounds used here the \(K\)-errors can be made smaller than the ideal Jensen lower bound by choosing \(L,C_0\) large, then \(\Gamma\gg(L+C_0)/\beta\), then \(R\gg1/\gamma\), holding all fixed as \(n\to\infty\). The extra \(C_\beta(\theta)\) in (21) contributes \(o(M)\) to the logarithm. Taking \(\delta,\gamma,\epsilon\downarrow0\) and \(R\to\infty\) gives the retained-plane pressure after normalization by \(M\), with the lower bound paying at most \(C\theta\omega_\beta\) from (23). The negative ideal pressure exists by the same superadditivity as before, now for increasing exponentials, and is finite and continuous at every negative argument by Jensen and convexity. It converges under angle exhaustion: from (5) with a decreasing guard envelope \(W\) of mean \(O(T)\), association gives
\[
    \mathbb E e^{-\theta S_T}\ge
     \mathbb E e^{-\theta S_{T,\beta}}\mathbb E e^{-C\theta\omega_\beta W}
      \ge \mathbb E e^{-\theta S_{T,\beta}}e^{-C'\theta\omega_\beta(T+1)}.
\]
The reverse moment bound follows by ordering. This permits \(\beta\downarrow0\) and proves (16).

## 4. Exact lower tail: finite-block lower bound and supporting slopes

For the ideal field, the increasing events \(\{S_T<2Tx\}\) concatenate by Poisson association, giving the analogously convex exact lower rate \(I_-(x)\). It is finite for \(x>0\): in each half on a positive-axial strip \(x_{\rm axial}\in[1/4,1/2]\), ask for one point of uniformly sufficiently small height, which bounds all \(H_j(E,u)\) for \(1\le u\le e\). It vanishes for \(x\ge m\) by ergodicity and convex continuation at \(m\). The negative counterpart of (4) follows by finite-grid bounds, now with no requirement on the far upper tail because the exponent has negative sign. Also \(I_-(m-\eta)\le C\eta^2\) near \(m\), by the finite-mark likelihood argument of §1 of the positive-pressure manuscript with **increasing** intensity by \(1+\epsilon\). On a fixed positive-measure compact visible angle set and a limiting time \(s\), ask for no original cheap point with \(x/e^s\le2\) below a fixed moderate normalized height; one inserted cheap point with \(1/4<x/e^s<1/2\) then lowers cost by a fixed positive amount. This has probability at least \(c\epsilon\) uniformly per time in the widened mark region, and insertions never increase the other costs. Hence the modified mean of \(S_T/(2T)\) is at most \(m-c'\epsilon\) for a fixed \(c'>0\). By Markov the probability of falling below \(m-c'\epsilon/2\) under this law is bounded away from zero for each fixed \(\epsilon>0\). The modified log likelihood again has mean \(O(\epsilon^2T)\) and variance \(O_\epsilon(T)\), proving the rate bound. The convexity and continuity arguments work with integer and then real block lengths as before; monotonicity now approximates thresholds from the opposite side.

For the actual lower-tail **lower bound**, do not require a smooth pressure. Fix a positive target \(x<m\), a slack \(0<\alpha<x\), and an integer block length \(T\). Use the same common axial window \([n^{-1/2+\delta}, n^{-\delta}]\) on all halves, chop it into \(K_n=\lfloor(1/2-2\delta)M/T\rfloor\) blocks of log length \(T\) starting at \(a\). For each block compute an upper surrogate by using only real points on the two incident walls in the finite rescaled rectangle
\[
        x/a\in[R_1^{-1},R_1 e^T],\qquad 0\le n a|z|\le R_1
\]
on each half, and use the exact radial programme with mean \(Y=1\) at each retained angle and axial \(u\) of that block. Infeasibility gives infinite cost, the function is decreasing, and the block contribution is an upper bound on the corresponding true radial integral when the interior-ball event holds. Keep \(T,R_1,\beta,\delta\) fixed for the limit in \(n\). On these rectangles the homogeneous limiting laws converge in total variation of the point configurations, uniformly over starting \(a\): the facets' local geometry is exactly the pair of rays for large \(n\) on the rectangles and the density approaches its vertex value uniformly; distinct half rectangles in the block are disjoint. The error in the radial coefficients in (6) tends uniformly to zero. On an ideal finite configuration possessing a point with \(x/a<1/2\) and one with \(x/a>2e^T\) in each half, the equality programmes are stably bracketing the whole block; the costs converge uniformly in angle and time by repairing any small mean error with \(o(1)\) weight on one of those two points. Such bracketing eventually holds almost surely as \(R_1\) increases. As the finite windows exhaust the quadrants the corresponding ideal costs decrease to the full relaxed scores, since equality has the same limit and finite balanced choices approximate that infimum. Dominated convergence on one successful finite bracketing window gives the integrated convergence at fixed block length. It follows using the strict threshold that, after \(R_1\) is large and then \(n\) large, the probability of each actual block surrogate being \(<2T(x-\alpha)\) is at least any fixed \(p<\Pr(S_T<2T(x-\alpha))\), uniformly in \(a\). Retaining only a subset of the angles can only help this probability.

Every block event is increasing in the real Poisson observations. No independence across overlapping windows is needed: association gives probability of their simultaneous validity at least \(p^{K_n}\). Also demand that the hull contain the fixed interior ball, and that the actual complementary radial loss (all excluded angles and unused axial intervals) be \(\le\alpha M\). This is an increasing event: define radial deficit on each fixed projected ray by one minus the largest radial parameter attained by the hull, taking no hit as a maximal deficit; under the interior event its integral equals the true radial loss on each fixed angular or axial subset. The complement of the interior event is exponentially rare, and the complementary loss has expectation at most \(C(\delta+\omega_\beta)M+O_{\beta,T}(\log M+1)\), by the mean-scale endpoint and strip bounds and \(\mathbb E U_n=O(M/n)\). Take \(\delta,\beta\) small relative to \(\alpha\); Markov gives this combined event probability at least \(1/2\) for large \(n\). Again association multiplies by at least \(1/2\). On the product event the block upper bounds plus complement give \(X_n<xM\), because \(2TK_n\le M\). Thus
\[
 \liminf M^{-1}\log\Pr(X_n<xM)
    \ge (1/2-2\delta)T^{-1}\log p .
\]
Let \(p\) approach its allowed value, \(T\to\infty\), then \(\alpha\downarrow0\) and the ancillary \(\delta,\beta\downarrow0\). This proves the matching direction \(\liminf\ge-I_-(x)\) for every \(0<x<m\). In particular the already proved mean-scale concentration forces \(I_-(x)>0\) there. Convexity, positivity and the quadratic bound give a supporting slope negative with magnitude \(O(m-x)\) when \(x\) is close enough to \(m\), by the secants from \(m\) and \(m-2(m-x)\). Equations (16) and the negative Laplace identity give Chernoff with precisely this slope, proving (17). Transfer both assertions to fixed size by the same independent Poisson \(n_\pm\) count sandwich: the exponential now increases with sample size, its discarded rare term is bounded by the exceptional probability, and slightly perturbed Laplace arguments squeeze by continuity. \(\square\)

**Scope.** The proof controls the long left-corner influence via its tilted moment (21), not by claiming that a model comparison is superexponentially accurate in probability. No claim is made for all negative thresholds, any higher-dimensional analogue, or differentiability of the pressure. Prior context is the same as in the upper-rate paper.
