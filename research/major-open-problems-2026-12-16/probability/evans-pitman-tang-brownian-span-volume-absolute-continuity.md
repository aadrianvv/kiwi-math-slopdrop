# Brownian span volume is absolutely continuous: the endpoint plateau theorem

**Original question.** [Evans–Pitman–Tang, *The spans in Brownian motion*, Ann. Inst. H. Poincaré Probab. Statist. 53 (2017), Open Problem 3.6, preprint p.11](https://arxiv.org/pdf/1506.02021#page=11) ask for diffuseness and absolute continuity, and the density if applicable, of \(S_1\) (span volume), \(T_1\) (first missing span), and \(R\) (longest complete excursion across levels). Here we settle the remaining \(S_1\) clause, with a nonnegative normalized density formula; an elementary closed form is not claimed. The [first-missing-span](evans-pitman-tang-first-missing-span-absolute-continuity.md) and [longest-excursion](evans-pitman-tang-longest-excursion-all-levels.md) clauses were addressed separately; the stronger common span-set plateau below also yields a shorter one-endpoint density argument for \(T_1\). The new input is the strict quenched Brownian-wall persistence exponent of [Mallein–Miłoś, Theorem 1.1 and Remark 1.3](https://arxiv.org/pdf/1507.08578#page=2) (Ann. Inst. H. Poincaré Probab. Statist. 55 (2019), [DOI](https://doi.org/10.1214/17-AIHP859)). A search for the exact span-volume question and for applications of that wall theorem to Brownian spans located no matching primary result.

For real Brownian motion \(B\), let
\[
 K_t=\{b-a:0\le a\le b\le t,\ B_a=B_b\},\qquad S_t=\operatorname{Leb}K_t .
\]
**Theorem.** For every deterministic \(t>0\), almost surely \(K_s=K_t\) for all \(s\) in some open neighborhood of \(t\). Consequently almost every path has an open dense full-measure set of locally constant span sets, and \(S_t\) is a continuous singular nondecreasing function of \(t\). Despite this time singularity, the fixed-horizon law of \(S_1\) is absolutely continuous on \((0,1)\), with the density in (5).

## 1. No first-contact lag at a fixed observation endpoint

Write \(W\) for a standard Brownian path on \([0,h]\), and set
\[
 q_\epsilon(W)={\bf P}\{\,\epsilon+X_u\ge W_u\text{ for all }0\le u\le h\mid W\,\}
\]
for an independent standard Brownian motion \(X\) started at zero. Put \(\gamma=\gamma(1)>1/2\) in Mallein–Miłoś's notation. For each fixed \(h>0\) and each \(\zeta>0\),
\[
             {\bf P}\{q_\epsilon(W)>\epsilon^{2\gamma-\zeta}\}
                    \ \longrightarrow\ 0\quad(\epsilon\downarrow0).       \tag{1}
\]
Indeed the theorem for survival with the terminal condition \(X_h>W_h\) gives the exponent \(2\gamma\) in probability as \(\epsilon\downarrow0\), by Brownian scaling to time \(h/\epsilon^2\) with starting cushion one. To discard the endpoint condition, conditional on \(W\) further condition \(X\) on \(X_h\): the Brownian bridge representation makes the survival probability nondecreasing in \(X_h\). The probability of survival with \(X_h>W_h\) is therefore at least \(q_\epsilon(W)\bar\Phi(W_h/\sqrt h)\). The Gaussian tail factor is positive a.s., fixed as \(\epsilon\) varies. This proves (1), and it applies to \(-W\) as well. Distributional scaling is sufficient; no pathwise small-cushion assertion is used.

Fix a deterministic \(t>0\). We claim almost surely there is no \(a\in(0,t)\) with \(B_a=B_t\) and either one of the two one-sided orders
\[
        B_{a-u}-B_a\ \ge B_{t-u}-B_t\quad(0\le u\le h),
 \qquad B_{a-u}-B_a\ \le B_{t-u}-B_t\quad(0\le u\le h)                      \tag{2}
\]
for any \(h>0\) with \(h\le a\). It is enough to rule out (2) on each fixed compact interval \(I=[a_0,a_1]\subset(0,t)\) with a chosen small positive \(h\), and then use countably many such intervals and \(h\)'s covering any possible positive choice. Choose a slightly larger older open interval \(J\) whose interior contains \([a_0-h,a_1]\) and is disjoint from \([t-h,t]\). Condition on the Brownian path off \(J\); this fixes the endpoint level \(z=B_t\) and the wall \(W_u=B_{t-u}-B_t\). The older path on a compact inner interval of \(J\) containing \([a_0-h,a_1]\) in its interior, read backwards, is conditionally absolutely continuous with respect to a Brownian motion started at an independent \(N(0,1)\) value. This follows from the Brownian bridge transition density on compact interior segments; it is an absolute-continuity claim, not a uniform density bound for the bridge. Thus it suffices to prove a null event under the product law of this independent older reference process \(Y\) and the original exterior. The marginal wall under this product law is standard Brownian, though \(z\) may depend on it.

In reversed older time, the question is whether for some \(\tau\) in a fixed compact interval we have \(Y_\tau=z\) and the future increments \(Y_{\tau+u}-Y_\tau\) dominate \(W_u\) on \([0,h]\), or the reverse. Discretize \(\tau\) at mesh \(\delta\) in a slightly larger interval. Fix a small \(b>0\) and let \(e=\delta^{1/2-b}\). With probability tending to one the modulus of \(Y\) over distances \(\delta\) is at most \(e\) on the relevant compact segment (use any Brownian Hölder exponent strictly between \(1/2-b\) and \(1/2\)). If a witness exists on this modulus event, a mesh point \(\tau_j\) has \(|Y_{\tau_j}-z|\le e\) and its future increments lie above \(W-2e\) or below \(W+2e\). At each deterministic grid point, \(Y_{\tau_j}\) has density bounded by an absolute constant and is independent of its future increments. Thus, conditional on the exterior, the union probability apart from the modulus exception is at most
\[
                 C\delta^{-1}e\{q_{2e}(W)+q_{2e}(-W)\}.                   \tag{3}
\]
By (1), on exterior sets of probability tending to one this is \(O(\delta^{-1+(1/2-b)(1+2\gamma-\zeta)})=o(1)\), taking \(b,\zeta>0\) sufficiently small because \(\gamma>1/2\). The estimate is uniform in \(z\); the dependence of \(z\) on the wall is harmless. Hence the reference event has probability zero and so does the original conditionally absolutely continuous event. This proves (2)'s exclusion.

In particular, at this fixed \(t\) no lag \(\ell\in(0,t)\) can have both \(B_t=B_{t-\ell}\) and all increments \(B_{v+\ell}-B_v\), \(0\le v\le t-\ell\), of one weak sign. Indeed set \(a=t-\ell\), \(v=a-u\), and use a sufficiently small positive \(h\) in (2). The equality factor \(e\) and the *quenched* (not annealed) wall exponent are both essential in (3).

## 2. A two-sided plateau of the whole span set

At fixed \(t\) almost surely \(B_t\ne B_0\) and there is a fixed interval \([0,r]\), \(r>0\), of spans already seen strictly before \(t\). For the latter, in \([0,t/2]\) take a level between the endpoint maximum and a higher interior Brownian value (existence follows by the forward and reversed oscillations). The component of the strict superlevel set containing that point is an interior complete excursion. If its endpoint separation is \(r\), then each \(0<\ell<r\) has a positive increment starting at its left endpoint and a negative one ending at its right endpoint, so it is a span; \(r\) and 0 are spans too.

For any continuous path, \(K_t\) is compact by projection of the compact set of equal-value pairs, and increases under interval enlargement. Suppose values of \(K_s\) differ for arbitrarily close \(s\to t\). Take a sequence of differing lags \(\ell_j\) in the larger span set and absent from the smaller, corresponding to horizons \(\min(s_j,t)\) and \(\max(s_j,t)\). The realizing pair for \(\ell_j\) must have later endpoint beyond the smaller horizon, hence tending to \(t\). Extract a lag limit \(\ell\in[0,t]\). The interior excursion rules out \(\ell=0\), while \(B_t\neq B_0\) rules out \(\ell=t\). Therefore \(B_t=B_{t-\ell}\), with \(0<\ell<t\). In the smaller window each \(\ell_j\) is missing, so its increments all have the same strict sign. Along a subsequence take that sign fixed; by continuity every increment of lag \(\ell\) on \([0,t]\) has the corresponding weak sign. One can first pass to the limit at starts \(v<t-\ell\) and then use continuity at the last start. This is exactly the excluded contact of §1, proving the plateau on both sides.

The compact-set and scalar-volume maps are jointly Borel: the existence of a pair with lag in a fixed compact lag interval is a closed projection locally in bounded time, and open lag tests follow by countable compact exhaustion. Equivalently a lag is present iff the extrema of its continuous increment family, parameterized over a fixed unit interval, straddle zero. Fubini applied to the Borel plateau event gives the full-measure assertion pathwise, and the set of locally constant times is open and thus dense. The time function \(S_t\) is right-continuous by nested compactness, and left-continuous because the only new lags at time \(t\) are contained in \(\{t-u:B_u=B_t,\ 0\le u\le t\}\). This set has zero Lebesgue measure for all \(t\) simultaneously by the Brownian occupation density on each integer horizon. Hence \(S_t\) is continuous and its Stieltjes measure is singular, supported on the complement of the full-measure open plateau set.

## 3. A one-dimensional density formula

Take \(U\) uniform on \((1,2)\), independent of a Brownian path through time 2. Brownian scaling gives
\[
                         S_U/U\ \stackrel{\rm law}{=}\ S_1.                \tag{4}
\]
For each path let \(\mathcal V\) list the distinct positive values of \(S_q\) at rational \(q\in(1,2)\), deleting repetitions by a fixed enumeration. Almost every \(t\in(1,2)\) belongs to one of these plateau values. Thus, on \(0<y<1\), one version of the density is
\[
           f_{S_1}(y)=\frac1{y^2}\,{\bf E}
               \sum_{v\in\mathcal V}v\,{\bf1}_{\{\,1<v/y<2,\ S_{v/y}=v\,\}}. \tag{5}
\]
The term is defined as zero outside the displayed time range. To verify (5), integrate an arbitrary nonnegative test of (4), partition the time integral by the countably many Borel sets \(S_t=v\), then substitute \(t=v/y\) on each and use Tonelli. The reciprocal is strictly monotone and smooth on \((1,2)\). The mass equals one; \(S_1>0\) from the interior excursion and \(S_1<1\) because continuity and \(B_0\ne B_1\) leave a whole interval of lags near one missing. The same calculation with \(T_t\), or any measurable positive degree-one homogeneous functional of \(K_t\), uses the identical span-set plateau (where defined), but the new clause of Open Problem 3.6 here is the span volume.
