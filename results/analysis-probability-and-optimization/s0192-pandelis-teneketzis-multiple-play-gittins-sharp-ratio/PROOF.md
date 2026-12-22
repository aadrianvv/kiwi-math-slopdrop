# The exact worst-case ratio of the multiple-play rested Gittins rule

Let \(m\ge1\) and \(0<\beta<1\). There are finitely many independent arms, each with a filtration indexed by its number of past pulls, and nonnegative rewards \(R_{i,k}\) on its \((k+1)\)-st pull. An unplayed arm is frozen. At each integer time play \(m\) distinct arms simultaneously; zero dummy arms can be used for the at-most-\(m\) convention. Each arm has \(\sum_{k\ge0}\beta^k\mathbb E R_{i,k}<\infty\), in particular this holds for uniformly bounded rewards. The full reward-and-signal processes of different arms are independent. The objective is expected total reward discounted by \(\beta\) per elapsed slot.

Write \(V_*\) for the optimal value and \(V_{\rm GI}\) for the value of playing the \(m\) highest ordinary single-arm \(\beta\)-Gittins indices, with any nonanticipating tie-breaking. Then
\[
 \boxed{V_{\rm GI}\ge c_m(\beta)V_*,\qquad
 c_m(\beta)=
 \min_{\substack{1\le d\le m\\ s=0,1,2,\ldots}}
 \frac{m-d\beta^s}{m-[d-r(1-\beta)]\beta^q},
 \quad ms=dq+r,\quad 0\le r<d .} \tag{1}
\]
The sole zero-over-zero term (\(d=m,s=0\)) is read as 1. This is the best constant for each fixed \(m,\beta\) over arbitrary finite numbers of arms, even for deterministic nonincreasing reward sequences. The bound also holds conditional on the initially observed arm information (with \(V_*\) the essential supremum there). For \(\rho=d/m\), an equivalent discount-uniform formula is
\[
 \inf_{0<\beta<1}c_m(\beta)
 =\min_{1\le d\le m}\inf_{0<x<1}
      \frac{1-\rho x}{1-\rho x^{1/\rho}}.                       \tag{2}
\]
In particular the sharp uniform-in-discount constant for \(m=2\) is \((2+\sqrt 2)/4\). Section 4 also gives a necessary-and-sufficient polynomial-size flow certificate of exact optimality on deterministic nonincreasing finite tapes.

**Original question and prior work.** [Pandelis–Teneketzis (1999), §5, printed p. 460](https://web.eecs.umich.edu/~teneket/pubs/GittinsIndexMultiplePlays-1999.pdf#page=12) ask for necessary and sufficient conditions for exact optimality of this very rule. Their Theorems 1–2 give sufficient separation conditions and their examples already show that the rule need not be optimal. Their running-minimum index transformation and its two expectation comparisons are prior, see (4) and (20)–(21), and their source [Ishikida (1992), §§6.2.1, 6.3.1](https://digicoll.lib.berkeley.edu/record/136946/files/ERL-92-60.pdf). Ishikida §§6.2.3 and 6.3.3 already analyze a finite, *undiscounted* multiple-pipe setting with bounded remaining work: an additive error bound and a length-one versus longer tape example exhibiting greedy's packing loss. We credit that antecedent for the extremal example's basic design. [Bertsimas–Niño-Mora (2000)](https://pubsonline.informs.org/doi/10.1287/opre.48.1.80.12444) obtain instance-wise bounds via restless-bandit LP relaxations and use a different primal-dual index. A targeted search did not locate (1) or an equivalent performance ratio for this rested rule. The new result is a sharp worst-case answer for the geometric objective, plus a restricted exact-optimality certificate, not a general characterization of exact stochastic optimality. It does not apply to restless arms, arbitrary signed rewards, finite-horizon Gittins variants, or learning-regret objectives.

## 1. The stochastic-to-monotone reduction, with its idle penalty

All quantities in this paragraph refer to one arm, and \(\mathcal F_k\) is what can be known after \(k\) pulls. For a constant charge \(a\ge0\), let \(F_k(a)\) be the single-arm stopping value
\[
  \mathop{\rm ess\,sup}_{\tau\ge0}
  \mathbb E\!\left[\sum_{j=0}^{\tau-1}\beta^j(R_{k+j}-a)
                       \,\middle|\,\mathcal F_k\right],
\]
where \(\tau\) is an own-arm stopping time measured from \(k\), and 0 denotes immediate retirement. The forced-first-pull value is \(H_k(a)=\mathbb E[R_k-a+\beta F_{k+1}(a)\mid\mathcal F_k]\), and \(F_k(a)=\max(0,H_k(a))\). These statements follow by finite-horizon stopping recursion and truncation: the omitted discounted absolute reward plus charges has conditional expected tail tending to zero, even for unbounded stopping times. Taking countably many rational \(a\) first and extending by the common \(1/(1-\beta)\)-Lipschitz bound gives simultaneous versions in \(a\). The same identities at an \(\mathcal F_k\)-measurable charge follow by rational simple approximations. This does not require that a stopping-ratio supremum be attained.

The ordinary Gittins index \(\nu_k\) is the conditional essential supremum over stopping times \(\tau\ge1\) of expected discounted reward divided by expected discounted number of pulls. It is finite, bounded by \(W_k=\mathbb E[\sum_{j\ge k}\beta^{j-k}R_j\mid\mathcal F_k]\), and is the unique zero of \(H_k\): for constant \(a\) the net reward of each such stopping time is its positive expected pull count (between 1 and \(1/(1-\beta)\)) times its ratio minus \(a\). This gives the sign of \(H_k(a)\) on either side of \(\nu_k\) at rationals, and then by continuity the zero, with strict decrease from the same pull-count lower bound. Set \(g_k=\min_{j\le k}\nu_j\), the nonincreasing envelope tape, and \(\Phi_k=F_k(g_k)\). Since \(g_k\le\nu_k\), a pull uses the equality \(F_k(g_k)=H_k(g_k)\); at the next state \(F_{k+1}(g_k)=F_{k+1}(g_{k+1})\), because when the minimum falls both stopping values are zero. Therefore
\[
  \mathbb E[R_k-g_k\mid\mathcal F_k]
      =\Phi_k-\beta\mathbb E[\Phi_{k+1}\mid\mathcal F_k].     \tag{3}
\]

For a policy write \(k_i(t)\) for the past pull count at time \(t\) and \(A_t\) for its selected subset. Conditional on the global past, (3) applies to each selected arm. Indeed on a fixed past action sequence the history and the next decision can use only the observed \(\mathcal F_{i,k_i(t)}\) and independent policy randomization. Independence gives the same conditional law for a pull of arm \(i\) as from its own observed information; taking the finite union over possible action sequences gives the claim. Inactive \(\Phi_i(t)=\Phi_{i,k_i(t)}\) do not change. Summing (3) and telescoping to time \(T\), conditional on the initially observed arm information \(\mathcal F_{\rm init}=\bigvee_i\mathcal F_{i,0}\), gives
\[
 \begin{split}
 &\mathbb E\!\left[\sum_{t<T}\beta^t\sum_{i\in A_t}
           (R_{i,k_i(t)}-g_{i,k_i(t)})\ \middle|\ \mathcal F_{\rm init}\right]\\
 &=-\beta^T\mathbb E\!\left[\sum_i\Phi_i(T)\mid\mathcal F_{\rm init}\right]
 -(1-\beta)\mathbb E\!\left[\sum_{t<T}\beta^t
         \sum_{i\notin A_t}\Phi_i(t)\ \middle|\ \mathcal F_{\rm init}\right].
 \end{split}                                                   \tag{4}
\]
Initially \(\Phi_{i,0}=F_{i,0}(\nu_{i,0})=0\). The terminal term goes to zero also with unbounded rewards as assumed. To see this, bound \(F_{i,k}\le W_{i,k}\) and use the conditional-law observation above. Then
\[
 \mathbb E[\beta^T W_{i,k_i(T)}\mid\mathcal F_{\rm init}]
 =\mathbb E\!\left[\beta^{T-k_i(T)}
        \sum_{j\ge k_i(T)}\beta^jR_{i,j}\ \middle|\ \mathcal F_{\rm init}\right].
\]
For \(k_i(T)<K\), this is bounded by \(\beta^{T-K}\) times the conditional expectation of the full discounted tape; on \(k_i(T)\ge K\), use the conditional expected discounted tail from \(K\), and let \(K\) go to infinity after \(T\). Thus any policy's expected reward is at most its expected envelope reward. The identity also shows why equality for the index rule holds.

In fact, along the index policy all arms with current \(\nu_i>g_i\) are selected, and the selection is always from the \(m\) highest \(g_i\)'s. At time zero these assertions hold, since \(g_i=\nu_i\). For the inductive step let \(P\) be the previous selected set. Any current strict inequality \(\nu_i>g_i\) is on an arm in \(P\), as all previous unselected arms had \(\nu_i=g_i\) and have not moved. For such an \(i\), \(g_i\) did not change since the previous decision, so it is at least every current index outside \(P\) by the previous envelope ordering. Its current actual index is strictly greater than all those outside indices, so it is selected. The remaining picks use \(\nu_j=g_j\). For each forced pick \(i\), the remaining candidates with \(g_j>g_i\) all belong to \(P\), and there are at most as many of them as there are free slots; hence none are passed over. This gives the envelope ordering for any tie-breaking. It also makes the idle penalty in (4) zero, since \(F_k(g_k)>0\) only when \(\nu_k>g_k\). The equality between the two expected rewards now follows. All actual rewards are integrable in total, as a local reward at pull index \(k\) never earns a calendar discount larger than \(\beta^k\).

## 2. A sharp deterministic packing inequality

Fix one realization of the envelope tapes; all are nonincreasing. At any fixed nonnegative reward threshold, each arm contributes an initial run of high plays (strictly above that threshold), of finite or infinite length. A largest-current-reward schedule is work-conserving on the high runs. Let \(s\) be the number of initial slots with \(m\) high plays; since no high arm becomes newly available, after this first full period all remaining high arms are served on every subsequent slot until they are exhausted. If \(s=\infty\), the high-play reward is already maximal. Otherwise let \(b<m\) be their number, and \(R_1,\dots,R_b\) their remaining high lengths at time \(s\). Write
\[
 G_{\boldsymbol R}=\frac{m(1-\beta^s)+\beta^s\sum_{i=1}^b(1-\beta^{R_i})}{1-\beta}
 \quad(\beta^\infty=0)
\]
for the greedy discounted high count.

A competing schedule has at most \(mT\) high plays in any \(T\)-slot prefix. If \(p_i\) is the work greedy did on still-unfinished high arm \(i\) before time \(s\), the completed arms have only \(ms-\sum_i p_i\) high plays altogether. Therefore the competing prefix has at most
\[
 ms-\sum_i p_i+\sum_i\min(R_i+p_i,T)
 \ \le\ ms+\sum_i\min(R_i,T)
\]
high plays as well. Its discounted high count is bounded by
\[
 O_{\boldsymbol R}=(1-\beta)\sum_{T\ge1}\beta^{T-1}
                    \min\{mT,\ ms+\textstyle\sum_i\min(R_i,T)\}.              \tag{5}
\]
This is just summation of cumulative counts against positive Abel weights. The case \(s=0\) is already optimal because all high arms are served in every slot when nonempty. For \(s\ge1\), \(O_{\boldsymbol R}>0\), including if some \(R_i\)'s are artificially set to zero.

Fix all but one residual length, allowing these other lengths to be zero or infinite. When that length increases from a finite integer \(h\) to \(h+1\), put
\[
 T_{\boldsymbol R}=\min\{T\ge1:\ mT>ms+\textstyle\sum_i\min(R_i,T)\},
\]
with the vector taken before the increase. The deficit on the right of this strict comparison is an increasing integer function of \(T\), with increments at least \(m-b\ge1\). The update affects the prefix upper bound by exactly one for \(T\ge\max(h+1,T_{\boldsymbol R})\), and zero otherwise. Also \(T_{\boldsymbol R}\) can only stay the same or increase by one under this update, since the deficit decreases by at most one. Thus the ratio of the marginal changes in \(G\) and \(O\) is
\[
      \frac{\Delta G}{\Delta O}
          =\beta^{s+h-\max(h,T_{\boldsymbol R}-1)} ,
\]
which is nonincreasing in \(h\). Consequently the ratio \(G/O\) at an intermediate \(h\) is never less than both its values at \(0\) and \(\infty\). Indeed it averages its initial ratio and all marginal ratios so far with positive weights; if it is below the initial ratio, the final marginal so far and all future marginals are no larger than it. Both sums converge at \(\infty\), by (5) and its geometric domination. Repeating coordinate by coordinate, the ratio is at least its smallest value when each residual length is either 0 or \(\infty\).

If \(m-d\) of the residual lengths are infinite and the rest are zero, then
\[
 (1-\beta)G=m-d\beta^s,\qquad
 (1-\beta)O=m-[d-r(1-\beta)]\beta^q,\qquad ms=dq+r .
\]
The latter formula counts \(m\) high pulls in slots \(0,\dots,q-1\), \(m-d+r\) in slot \(q\), and \(m-d\) thereafter, as prescribed by the min in (5). We get (1) at every threshold. Integrating over thresholds by the layer-cake formula gives the same comparison on each realization between the largest-envelope schedule and any schedule. Couple their arm sequences by taking them in advance even though neither policy sees future data; the deterministic comparison is pathwise on these full tapes. Taking expectations and using (4) proves the lower bound in (1). It works conditional on the initial information as well because it applies to every competitor with the same almost-sure bound on conditional reward. In particular the expected envelope of the largest-envelope rule is finite by (4), and the pathwise bound makes all competitors' expected envelopes finite.

## 3. Sharpness and discount dependence

For given \(s,d\) with \(s\ge1\) and \(d<m\), take \(ms\) one-pull arms with reward \(1+\varepsilon\) on the first pull, zero afterward, and \(m-d\) arms with reward 1 on every pull. All arms are deterministic and nonincreasing, so their index is the next reward. Greedy spends the first \(s\) slots on the one-pull arms; a competitor uses all immortal arms throughout and spends its \(d\) remaining slots on the one-pull arms until they are gone. At \(\varepsilon=0\) their limiting rewards are \(G,O\) exactly as above. For \(\varepsilon>0\) every greedy tie-breaking has the same reward, and the ratio to the optimum is at most the ratio to this competitor. Letting \(\varepsilon\) decrease to zero proves sharpness. Scaling ensures any prescribed positive uniform reward bound. One can instead truncate the immortal tapes at an arbitrarily large finite length, which changes the two rewards by a vanishing discounted tail. For \(m\ge2\) the minimum is attained at finite \(s\ge1\) with \(d<m\), since \(s\to\infty\) gives 1 uniformly over \(d\), \(s=0\) or \(d=m\) gives 1, and \(s=1,d=1\) gives a strictly smaller ratio. For \(m=1\) the constant is 1.

By convexity, \(\beta^{r/d}\le1-(r/d)(1-\beta)\); consequently \((1-\beta)O\le m-d\beta^{ms/d}\) in the last display of §2. This yields the lower bound in (2) with \(x=\beta^s\). Conversely choose \(s\) a positive multiple of \(d\), force \(r=0\), and take \(\beta=x^{1/s}\) for any \(0<x<1\). For \(m=2,d=1\), the ratio in (2) is \((2-x)/(2-x^2)\), minimized at \(x=2-\sqrt2\). The infimum over all \(m,\beta\) is also characterized by the same two-variable infimum with arbitrary \(0<\rho<1\), by rational density. No numerical optimization is needed for (1) or (2).

## 4. Exact optimality on deterministic nonincreasing finite tapes

Let the nonnegative tapes \(r_i(k)\) be deterministic, nonincreasing, and each eventually zero. Fix a horizon \(H\), known weights \(w_0\ge\cdots\ge w_{H-1}\ge w_H=0\), and \(m\) distinct pulls per slot; optionally include zero dummies. Put \(G_i(k)=\sum_{j<k}r_i(j)\) and let \(N_i(t)\) be the number of pulls through and including slot \(t\). The exact reward is
\[
       \sum_{t=0}^{H-1}(w_t-w_{t+1})\sum_i G_i(N_i(t)).
\]
Build a network: time node \(t\) supplies \(m\) units and can send at most one to each node \((i,t)\) at zero cost. The nodes of each arm form a forward time chain ending in a common sink. The arc leaving \((i,t)\) carries \(N_i(t)\) and has convex integer cost \(k\mapsto-(w_t-w_{t+1})G_i(k)\). Replace it by \(H\) unit-capacity parallel arcs of the corresponding nondecreasing marginal costs. An integral flow is a feasible allocation, and filling the cheapest \(k\) parallel arcs for its allocation gives exactly minus its reward. Conversely all feasible schedules give such flows. Thus the minimum cost is the negative of the optimal reward.

In particular for the geometric infinite horizon we may take \(H\) to be the total number of strictly positive entries of the tapes, taking the all-zero case separately. In any schedule, discard zero-reward pulls and compress away global slots with no positive pull. The positive entries used are unchanged in their local order, and all occur earlier within \(H\) slots. Fill any vacant processors if required, preserving all scheduled arm-time selections: adding selections cannot delay any of that arm's local rewards, so the discounted nonnegative total cannot fall. Thus the optimum over \(H\) slots equals the full optimum. The Gittins rule for these tapes simply chooses the greatest current rewards and exhausts all positive entries in at most \(H\) slots. The flow of its first \(H\) slots is optimal **if and only if** its residual graph (after the cheapest-arc lift) contains no negative-cost directed cycle. One direction augments such a cycle; in the other direction a better flow's difference decomposes into residual cycles, one of which must have negative cost. This gives a polynomial-size test on explicitly listed tapes and a concrete certificate in the old problem's nonincreasing deterministic subclass. It does not provide an exact test for arbitrary stochastic arms or deterministic nonmonotone input.
