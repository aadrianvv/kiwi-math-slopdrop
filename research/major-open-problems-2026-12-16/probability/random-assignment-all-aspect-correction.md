# Assignment's law-dependent correction in all rectangular regimes

Same-package companion, 18 December 2026. Independently checked companion. This uses the two-type Poisson tree theorem in the [strictly rectangular manuscript](random-assignment-rectangular-finite-size.md). No higher correction or CLT is asserted.

Let \(m\to\infty\), \(1\le n=n(m)\le m\), with **no restriction on the aspect ratio or on whether \(n\) diverges**. Costs are \(g_e(X_e)\) on \(K_{n,m}\), with independent mean-one exponential \(X_e\). Allow deterministic edge-dependent nonnegative nondecreasing \(g_e\), with a common leading slope \(a>0\) and uniformly bounded quadratic coefficients \(b_e\):
\[
 g_e(x)=a x+b_e x^2+x^2 r_e(x),\qquad
 \lim_{t\downarrow0}\sup_{\text{arrays},e,\ 0<x\le t}|r_e(x)|=0 .
\]
Suppose \(\sup_{\text{arrays},e}\mathbb E g_e(X_e)<\infty\) (first moments only). Let \(C_{n,m}(g)\) be the minimum total one-to-one cost saturating the smaller side, \(\bar b_{n,m}=(nm)^{-1}\sum_e b_e\), and write \(C_{n,m}(X)\) for exponential costs. Then
\[
 \boxed{\displaystyle
 \mathbb E C_{n,m}(g)
 =a\,\mathbb E C_{n,m}(X)
 +\frac{n}{m^2}\bar b_{n,m}\,B(n/m)
 +o(n/m^2),}
 \tag{1}
\]
where the exponential mean is the exact Coppersmith–Sorkin sum, and
\[
 B(v)=\frac{2\operatorname{Li}_3(v)+\int_0^v u^{-1}\log^2(1-u)\,du}{v}
      \quad(0<v<1),\qquad B(0)=2,\quad B(1)=4\zeta(3).
\]
The endpoints are the continuous extensions: the numerator is \(2v+O(v^2)\) near 0, and substitution \(t=1-u\) and positive-term expansion of \(1/(1-t)\) give \(\int_0^1\log^2(1-u)\,du/u=2\zeta(3)\).

The proof is split between comparable side sizes and the new thin regime \(n/m\to0\); the latter must not use polynomial-in-\(m\) moments on an event known only to be polynomially small in \(n\). The finite first moment is sufficient because every large bad-cost contribution can be bounded conditional on the labels of the exponential variables at finitely many small thresholds.

## 1. Conditional first moments, common-law comparison, and heterogeneity

If an event \(E\) depends only on the labels of all \(X_e\) relative to a finite collection of thresholds with maximum \(T\le T_0<\infty\), then
\[
 \mathbb E\!\left[\mathbf1_E\sum_e (g_e(X_e)+X_e)\right]\le C nm\,\mathbb P(E).
 \tag{2}
\]
Conditional on all labels, a term with \(X_e\le T\) is bounded by \(g_e(T)+T\); monotonicity gives \(g_e(T)\le e^T\mathbb E g_e(X_e)\). If the label is above every threshold, condition just on \(X_e>T\) (all other labels are independent); the conditional first moment is bounded by \(e^T\) times the unconditional one. This proves (2). In particular a union-probability polynomial in \(m\) can absorb the whole cost on the comparable regime using just first moments.

Denote the exponential and transformed optima by \(M_X,M_g\), each matching all smaller-side vertices. Set \(T_r(M)=n^{-1}\sum_{e\in M}(mX_e)^r\). The required inputs in either aspect regime are a uniform bound on \(\mathbb E T_4\); all selected underlying costs tending uniformly to zero on an event whose complement contributes \(o(n/m^2)\) both to the cost comparison and to the expected Taylor terms; and expected disagreement fraction between the optima tending to zero. The event and these assertions are proved below.

Exp costs are continuous, so \(M_X\) is a.s. unique. Exchangeability of the array under arbitrary separate row and column permutations gives exactly
\[
 \frac1n\mathbb E\sum_{e\in M_X} b_e(mX_e)^2
     =\bar b_{n,m}\,\mathbb E T_2(M_X).
 \tag{3}
\]
With \(K\) the disagreement count and \(B_*=\sup |b_e|<\infty\), the difference between the weighted second-moment averages for the two optima is at most
\[
 B_* (K/n)^{1/2}\left(T_4(M_g)^{1/2}+T_4(M_X)^{1/2}\right).
\]
It has expectation \(o(1)\) by Cauchy–Schwarz. Thus the spatial profile enters only through its mean, whether or not the tie-breaking rule for \(M_g\) is exchangeable.

The exact pointwise sandwich
\[
 \sum_{e\in M_g}\big(g_e(X_e)-aX_e\big)
 \ \le C_{n,m}(g)-a C_{n,m}(X) \ \le
 \sum_{e\in M_X}\big(g_e(X_e)-aX_e\big)
 \tag{4}
\]
follows from the two optimality inequalities. On the good event each sum equals \(n/m^2\) times the corresponding weighted average of \((mX_e)^2\), up to Taylor error \(o(n/m^2)\) in expectation by uniformity of \(r_e\) and the moment bound. The negligible bad-event contribution, (3), and \(\mathbb E T_2(M_X)-B(n/m)\to0\) then imply (1).

## 2. Comparable dimensions, including nearly balanced rectangles

It suffices to consider a sequence \(n/m\to v>0\). The simultaneous cheap-subgraph repair in §4 of the fixed-ratio manuscript requires only that \(n/m\) be bounded below and \(n\le m\), not that it be bounded away from 1. Its probability \(1-O(m^{-D})\) and order statistics \(O(\ell_s^2/m)\), \(\ell_s=1+\log(m/s)\), consequently hold here. For the transformed optimum, the repair bounds the sorted selected transformed values, not the underlying values directly. Coordinatewise uniform comparability for small \(x\), and its uniform positive lower bound beyond a small radius, converts that into the same order-statistic bound for the underlying values even when the \(g_e\)'s differ. In detail, the largest transformed value tends to zero; all selected \(X_e\) are therefore in the range \(g_e(X_e)\ge aX_e/2\), and taking order statistics preserves this coordinatewise inequality.

On the simultaneous event, \(T_r=O_r(1)\) and all selected \(X\)'s are \(O(\log^2 m/m)\). On its complement, \(T_r\le (m^r/n)\sum_e X_e^r\), with \(L^2\)-norm \(O_r(m^{r+1})\), so its expectation there tends to zero for \(r\le4\) by choosing \(D=40\), for example. The cost difference in (4) multiplied by \(m^2/n\) is \(o(1)\) in expectation on its complement by (2). Also \(0\le X(M_g)-X(M_X)=O(n/m^2)\) on the good event by the uniform Taylor inequality and the transformed optimality; the expected contribution on the complement is negligible even at that scale by (2), or the ordinary exponential bound. Thus \(M_g\) is an exponential near-optimum in expectation. For \(v<1\) the fixed-ratio PWIT theorem gives vanishing expected disagreement and the moment limit \(B(v)\).

For \(v=1\) both types have intensity 1 in the truncated local tree limit, so the underlying uncolored limit is the usual PWIT. The exact exponential mean tends to \(\zeta(2)\): it is bounded above by the \(m\times m\) mean, and for each fixed \(w<1\) it is bounded below eventually by that of the \(\lfloor wm\rfloor\times m\) problem by restriction to a subset of left rows and nonnegativity. Formula (7) in the rectangular manuscript gives limiting lower bound \(\operatorname{Li}_2(w)\), then use \(w\uparrow1\). Any joint marked subsequential limit as in §4 of that manuscript has **both** types perfectly matched: the unmatched right probability is \(1-n/m\to0\), and the expected scaled selected length at a right root (set it to zero when unmatched) is the finite total cost, so no additional matches escape a length cutoff. The analogous left-root tightness applies. After forgetting types these are invariant full matchings, of expected root weight at most \(\zeta(2)\) by Fatou. [Aldous (2001), Propositions 17–18](https://arxiv.org/pdf/math/0010063#page=20) gives uniqueness of the optimum and its density on this PWIT, and [Bandyopadhyay (2011)](https://ems.press/journals/zaa/articles/4488) gives endogeny of the logistic messages, so that the two limit optima agree on the same weighted tree. Hence expected disagreement vanishes also here, and the selected second moment tends to \(4\zeta(3)\) by the bounded fourth moments. This uses the older square **infinite-tree** theorem, not an unproved comparison of finite square and rectangular optimizers. The root may be restricted to the left type: any uncolored almost-sure uniqueness under the mixture of the two types holds conditionally on either, and the uncolored local tree at either type is the same rate-one PWIT with the same deterministic canonical matching.

## 3. The thin regime \(n/m\to0\)

First derive a fallback which is uniform in arbitrarily large \(m\). Write \(R_i\) for row \(i\)'s \(n\)-th smallest exponential value, \(R_*=\max_i R_i\). At any optimum every selected transformed value in row \(i\) is at most \(C R_i\) whenever \(R_i\) is in a common fixed small neighborhood of 0: at most \(n-1\) columns are occupied by other rows, so at least one of the \(n\) cheapest underlying columns is available for row \(i\); moving to that column cannot improve an optimum. The uniform bounds \(g_e(x)\le Cx\) near 0 and \(g_e(x)\ge ax/2\) near 0, with uniform positive lower bound beyond a fixed small radius, give some \(\tau>0,C'>0\) such that on \(R_*\le\tau\), all underlying selected values are at most \(C' R_i\) in both models. This argument does not require comparing transforms belonging to different edges at arbitrary sizes.

The standard independent exponential spacing formula, for \(m\ge2n\), gives the stochastic dominance
\[
 m R_i\preceq 2\Gamma(n,1).
\]
Thus the \(L^2\)-norm of \(n^{-1}\sum_i (mR_i)^r\) is \(O_r(n^r)\), independent of \(m\). For any fixed sufficiently small \(\tau>0\), and \(n/m\to0\), its exponential moment gives \(\mathbb P(R_*>\tau)\le n2^n e^{-m\tau/4}=O(e^{-c_\tau m})\). The event is determined by threshold labels at \(\tau\); (2) makes the full cost there negligible even after multiplying by \(m^2/n\). Underlying exponential moments on that event can use the crude array sum as in §2 and its exponential probability.

When \(n\to\infty\), define \(\ell_j=1+\log(n/j)\), with cheap threshold \(A\ell_j/m\). For a fixed left set \(U\) of size \(u\), its number of neighbors at level \(u\) is
\(\operatorname{Binomial}(m,1-e^{-Au\ell_u/m})\). Since \(u\ell_u\le n\) and \(n/m\to0\), its mean is at least \(Au\ell_u/2\) for all sufficiently large arrays. For \(A\) large, the probability of fewer than \(2u\) neighbors is at most \(e^{-Au\ell_u/16}\) by the usual half-mean Chernoff bound. Multiply by \(\binom nu\), then sum over \(u\): since \(u\ell_u\ge 1+\log n\), the resulting exception is \(O(n^{-D})\) for any desired fixed \(D\) if \(A\) is large enough. **There is no union over right-side sets** here. Thus simultaneously for every \(j\le u\le n\), every such left set expands at level \(j\) by monotonicity of the cheap threshold. In every matching of deficiency \(j\), forward reachability from all unmatched left vertices doubles until its neighbor set cannot fit among the fewer than \(n\) matched right vertices; an augmentation using \(O(\ell_j)\) cheap edges follows. No backward search or large-set connector is needed. Deleting the \(s\) largest transformed (or exponential) edges and repairing as before yields selected underlying order statistics \(O(\ell_s^2/m)\) for both optima.

On this good event \(T_r=O_r(1)\) and the largest selected \(X\) is \(O(\log^2 n/m)=o(1)\). On its complement intersected with \(R_*\le\tau\), the preceding row fallback yields
\(\mathbb E[T_r;\text{that complement}]=O_r(n^{r-D/2})=o(1)\) for \(r\le4\), by Cauchy–Schwarz. Taylor residuals of either selected sum are bounded by \(C\sum X_e^2\) there, so their expectation is negligible after multiplying by \(m^2/n\). Together with the exponential estimate on \(R_*>\tau\), this establishes all the required good-event and moment controls.

If \(n\) is bounded on the sequence in question, use the row fallback alone, with \(R_*\le m^{-1/3}\); its complement has probability \(O(e^{-c m^{2/3}})\) by the same spacing bound and is determined by labels at \(m^{-1/3}\). All \(T_r\) remain bounded in expectation and the largest selected underlying \(X\) tends to 0 on this event. Equation (2) again handles the full bad cost, and the array sum controls bad exponential moments. Any sequence with \(n/m\to0\) admits these two cases along further subsequences, which suffices.

Finally let \(L_i\) be the ordinary row minimum. Greedily assigning rows to the cheapest currently available column gives
\[
 0\le \mathbb E X(M_X)-n/m
 \le\sum_{j=0}^{n-1}(m-j)^{-1}-n/m=O(n^2/m^2).
\]
By the same uniform Taylor comparison already used, \(\mathbb E X(M_g)-\mathbb E X(M_X)=O(n/m^2)\) (on all good events the absolute transformed-minus-linear differences are bounded by \(C\sum X_e^2\); on \(R_*>\tau\) or its bounded-\(n\) analogue use (2)). In particular for either matching the average expected excess over the row minima, multiplied by \(m\), tends to zero. At a uniform row, if the selected column differs from the row-minimizing column, then either the gap between its first two order statistics is at most \(\eta/m\), or its selected excess over the minimum is at least \(\eta/m\). The probability of the first event is at most \(\eta\) by the exponential spacing law, and that of the second is \(o(1)/\eta\) by Markov. Let \(\eta\downarrow0\) after the limit. Both matchings therefore agree with row minima on all but a vanishing expected fraction of rows (no independence between those events is used). The scaled minimum at a uniform row has exactly law \({\rm Exp}(1)\). Together with the fourth moment bound this proves \(\mathbb E T_2(M_X)\to2\), and the two coupled optima have vanishing disagreement. This is the \(B(0)\) endpoint desired in (4).

Every sequence of aspect ratios has further converging subsequences. The respective proofs have all the same formula (1) with continuous \(B\), so (1) holds on the original arbitrary sequence.

**Scope.** This companion absorbs the square distributional-coefficient result and strictly rectangular coefficient into a single exact expansion around the known exponential mean. In particular it does not presume that a smooth exponential \(1/m\) term remains uniform through \(n/m\uparrow1\). Heterogeneous first slopes \(a_e\) are not covered; the common linear term is essential to the coupling. No quenched or Gaussian limit is asserted.
