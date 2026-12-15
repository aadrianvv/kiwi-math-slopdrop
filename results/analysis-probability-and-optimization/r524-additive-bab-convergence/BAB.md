# Complete convergence and edge speed of the biased annihilating branching process on the line

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r524.md). This is not peer review or formal verification.

This uses the moving-frame and smoothing arguments in the [pinned line manuscript](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/fa1f-ergodicity/PROOF.md), and the line coupling in [R438's front-profile proof](../r438-fa1f-profile-speed/PROOF.md#2-marked-fronts-and-distance-to-an-infection). The **additive constraint** here is important: this is a different chain from the indicator-constraint FA-1f process.

## 1. Model, results and comparisons

Use [Swart's Banff notes, (1.4)](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=6), writing $q$ for his $p$ and $p=1-q$. At rate one each site of $\mathbb Z$ chooses a uniformly random nearest neighbor. If this neighbor is occupied, the site refreshes to Bernoulli$(q)$, independently. Let $A_s$ be the occupied set and $\pi$ product Bernoulli$(q)$. In [Neuhauser–Sudbury's 1993 process](https://doi.org/10.2307/1427494) the directed occupied-neighbor birth and death rates are $\lambda,1$: take $q=\lambda/(1+\lambda)$ and read the process at time $2(1+\lambda)t$ to recover the Neuhauser–Sudbury process at time $t$, as in Swart's (1.5).

**Theorem.** For every $0<q\le1$ there exist $v_0,c,C>0$ such that from every deterministic initial state with a particle in $[-v_0s,v_0s]$,
$$
    \left\|\mathcal L(A_s\cap[-v_0s,v_0s])-\pi_{[-v_0s,v_0s]}
           \right\|_{\rm TV}\le C e^{-cs}.                         \tag{A1}
$$
Thus for every initial law, the weak limit is $\pi$ with weight $\mathbb P(A_0\ne\varnothing)$ and the empty point mass with the remaining weight. For every nonempty start bounded above the right edge satisfies
$$
 \frac{\max A_s}{s}\longrightarrow v(q)\quad\text{a.s.},\qquad
 \frac{q^2}{2(1+p^2)}\le v(q)\le\frac{q^2}{2},\qquad
                  v(q)=q^2/4+O(q^{5/2})\quad(q\downarrow0).         \tag{A2}
$$

[Sudbury's 1993 letter, §2.3](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/CD3DF62B4144E40E4E1D24EE4BF87089/S0001867800025878a.pdf/div-class-title-the-survival-of-various-interacting-particle-systems-div.pdf#page=2), explicitly asks for convergence from finite nonempty starts for every $\lambda>0$. The all-parameter complete-convergence question of Neuhauser–Sudbury is recorded in [Swart, pp. 7–8](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=8), including the prior large-parameter range and the distinction from ordinary FA-1f. The positive speed and the small-$q$ equivalent appear on [p. 18](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=18). For comparison [Sudbury 1997](https://doi.org/10.1016/S0304-4149(97)00027-6) addressed translation-invariant initial laws and convergence to a mixture; [Sudbury 1999](https://doi.org/10.1239/aap/1029955207) gave convergence for finite nonempty starts at $\lambda\ge0.0347$ and edge-speed bounds. [Martinelli–Shapira–Toninelli, §5, Applications 1–2 and Remark 5.5](https://arxiv.org/pdf/2510.20461v1#page=21) obtain all-parameter linear particle-number growth for finite nonempty starts and exponential local convergence from Bernoulli starts, with some inhomogeneous Bernoulli starts also covered. Growth of the number need not by itself give advance on both sides or local relaxation from a seed. The proof below addresses the unrestricted one-dimensional initial-state and parameter problem. No assertion is made in higher dimension, or about the separate process-level scaling limit in Swart's Conjecture 1.7.

## 2. The moving frame

For $q=1$ there are only births. A seed reaches a site $n$ steps away in time stochastically bounded by a sum of $n$ independent exponentials of rate $1/2$ by following successive births, so (A1) follows by exponential tails. The right edge then advances as a rate-$1/2$ Poisson process. Henceforth $0<q<1$.

Use the faster chain observed at time $2t$ and index it by $t$. Its refresh rate is
$$
                     C_i=\eta_{i-1}+\eta_{i+1}.
$$
Construct it using rate-two clocks and independent choices of the inspected neighbor. The rightmost particle $X$ still advances at rate $q$ and retreats at rate $pY_1$, with $Y_i=\eta_{X-i}$ for $i\ge1$ and $Y_0=1$. A possible update from the other neighbor is inactive in each of these edge moves. In the tail frame the push and shift rates are thus unchanged from [pinned line manuscript, §2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/fa1f-ergodicity/PROOF.md#2-a-uniform-positive-front-displacement), and the interior refresh rate is now $C_i=Y_{i-1}+Y_{i+1}$.

We detail why the strict moving-frame entropy estimate there applies with this rate. Finite propagation bounds for ordered site rings have $(2t)^j/j!$ in place of $t^j/j!$, and the analytic-vector cylinder argument uses a larger constant and smaller fixed time. Every prefix has positive probability under a stationary frame law by the same finite prescribed rings, now also choosing the desired occupied neighbor. With the notation of that proof, $\ell(u)=\log(up/((1-u)q))$, $\theta_i^n$ the conditional occupation probability given the rest of the prefix,
$$
             I_i(n)=E[C_i(\theta_i^n-q)\ell(\theta_i^n)]
                 \qquad(i<n)
$$
is again nonnegative and increasing in $n>i$ since the weight is measurable given the other sites. The exterior refresh error $B_n$ there uses this $C_n$ and remains bounded above: its small conditional probability estimates cost at most an extra factor two. The shift calculation and the predictor inequality are unchanged. Consequently (3) there holds with the new $I_i(n),B_n$ and the original $J_n,d_n$, and the sum of the limiting $I_i$ is finite. The interior part of $B_n$ still vanishes by Cauchy–Schwarz since $C_n\le2$, giving $\limsup B_n\le0$.

The zero set of dissipation on a remote block has not changed: the internal rates are bounded by the full rates, and the allowed flips are the very same. Thus (4) there holds. In the spatial average argument each remote term $E[f C_i(q-Y_i)]$ is still at most $C\|f\|_\infty\sqrt{I_i(i+1)}$ in absolute value by boundedness of $C_i$ and conditional Cauchy–Schwarz. In particular, for any extremal invariant law $\mu$ and any subsequential Cesàro tail density $\alpha$, that argument gives
$$
   0<J_\infty+\sum_{i\ge1}I_i(\infty)
       \le (-\log p)\frac{\alpha}{q}v_*,
                       \qquad v_*=q-pE_\mu Y_1 .                  \tag{A3}
$$
Strict positivity follows as before since zero interior costs would force product prefixes by the legal flip ratios with an occupied pin, and product gives $J_1>0$. In particular $v_*>0$. Compactness and minimization at an extreme point, followed by the occupation-measure argument of [pinned line manuscript, §2.3](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/fa1f-ergodicity/PROOF.md#23-spatial-averages-under-an-extremal-front-law), give a fixed $T$ with strictly positive mean front displacement uniformly over all tails.

## 3. From drift to convergence and existence of the speed

Here are the changes needed in [pinned line manuscript, §§3–6](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/fa1f-ergodicity/PROOF.md#3-empty-runs-and-simultaneous-drift) to deduce (A1).

* The geometric evolution of gaps is identical: the legal flips have precisely the same support. Each site has rate-two potential rings, independent between sites; all ordered-ring bounds use twice the interval duration. The number of transfers along a followed infection has rate at most two. A list of tracked gap endpoints and adjacent inside sites has total potential ring rate at most eight times the number of gaps, with bounded multiplicity. Thus the Poisson bounds still hold with fixed enlarged constants. The comparison of long-gap tips to free fronts holds on the complement of the same ordered-ring events, now with error $CM(2T)^M/M!$. With the uniform positive displacement just proved, the truncation, alternating-color and Cauchy–Schwarz arguments give (5)–(7) there, including half-line gaps.
* For the entry-label estimate (9) replace $T^r$ by $(2T)^r$. The needed disjoint ring events use independent site clocks, and (10) and the ensuing factorial summation giving (8) are unchanged with this substitution.
* In the finite-box entropy argument the sites contribute with the new rates, again independent of the bit being refreshed. Product law remains reversible. Internal block rates are bounded by full rates, the nonempty class of each block is connected, and every legal flip rate is at least $\min(p,q)$. Thus the same fixed-block Poincaré and entropy estimates hold. The cyclic coupling uses the same clocks, neighbor choices and outcomes, so the ordered-ring error in (12) uses $(2s_0)^w/w!$ and the independent-box concentration estimates are identical. The equilibrium spectral-gap lower bound remains valid directly by form domination of the old line constraints.
* With the enlarged finite-propagation constant chosen first, the final smoothing, exterior resampling and $L^2$ contraction of §6 give (A1) in the faster clock, hence in the stated one by changing constants.

For the speed, we use the unmarked line version of [R438's front-profile proof, §§2–4](../r438-fa1f-profile-speed/PROOF.md#2-marked-fronts-and-distance-to-an-infection). The uniform drift and exponential displacement moments give (P4) there. The same large-distance comparison, using rate-two ordered rings and the transfer bound, gives (P5) on the line and on finite intervals with occupied pins (near a pin behind the tracked tip one uses the marked-front argument of §2 there: finite-mark reversible weights are unchanged and infinite in total, and the mark itself does not update). Indeed the finite-mark communicating classes and their reversible weights are exactly as before, including the fixed exterior pin counted as a possible front. This gives the same uniform drift for marked frames by compactness. The proof of (P6) uses only a lower bound on legal flip rates, the unchanged product law, domination of internal entropy dissipation and (P5). In the moving-frame coupling the two-site freezing event now has probability $e^{-4r}$, not $e^{-2r}$, where $r=\lceil(\log\log t)^{20}\rceil$. The three systems on this event are independent conditional on the starting states, with the frozen particles acting as pins. All propagation estimates use the doubled clock rates and larger fixed buffers. Since $e^{-4r}=t^{-o(1)}$, the final trial estimate still gives (P7), in particular uniqueness of the stationary frame law.

For each fixed start the empirical frame measures now converge almost surely to this law: on a countable family of cylinder indicators the Dynkin martingales have bounded bracket rate, hence divided by time tend almost surely to zero. Every subsequential limit on the compact state space therefore annihilates the cylinder generator, which implies invariance by the cylinder argument in §2. The position martingale has bounded bracket rate as well. It follows that $X(t)/t\to v_*$ almost surely, so $v(q)=v_*/2$ in the specified clock. The weak limit for arbitrary initial laws follows from (A1) by conditioning on the initial state, keeping the empty state absorbing.

## 4. Low-density coefficient

In (A3) we have $\alpha\le q$: the remote marginal on each fixed length $l$ is asymptotically within vanishing TV distance of a mixture of the empty state and product conditioned nonempty, as in [pinned line manuscript, §2.2](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/fa1f-ergodicity/PROOF.md#22-entropy-at-the-remote-end). Its final bit has limsup mean at most $q/(1-p^l)$; now send $l\to\infty$. Thus the budget in (A3) is at most $(-\log p)v_*$. Put
$$
            m=E_\mu Y_1,\quad m_2=E_\mu Y_2,\quad
            u=E_\mu Y_1Y_2,\quad \Delta=m-q .
$$
With the additive refresh rate, the **new** first-bit identity is
$$
      L Y_1=2(q-Y_1)+q(1-Y_1)Y_2,\quad
        \Delta=\tfrac q2(m_2-u)>0,\quad
        v_*=q^2-p\Delta.                                           \tag{A4}
$$
Indeed the first site behind the front refreshes at rate $1+Y_2$ besides the two shifts. Positivity follows from positive prefix probabilities. In particular $v_*\le q^2$.

As in [R438's speed companion, (S5)](../r438-fa1f-profile-speed/SPEED.md#1-the-entropy-budget), retain just $J_1=v_*\log(q/(pm))$ and the unweighted first-coordinate cost $\Delta\log(mp/(q(1-m)))$, bounded above by $I_1(\infty)$ since $C_1\ge1$ and by Jensen. Subtracting these from the budget gives
$$
               0\le(v_*-\Delta)\log(m/q)
                               -\Delta\log(p/(1-m)).
$$
The ratio of the second logarithm to the first is at least $q/p$ by integrating $1/(1-x)$ and $1/x$ from $q$ to $m$. Thus $v_*\ge\Delta/p$, proving the lower bound in (A2) by (A4).

Finally $m=q+O(q^2)$ and the whole budget is $O(q^3)$ as $q\downarrow0$. At site two on $\{Y_1=1\}$, and site one on $\{Y_2=1\}$, use that $C_i\ge1$ and the conditional entropy bound (S6) of [R438's speed companion](../r438-fa1f-profile-speed/SPEED.md#2-small-local-errors). This gives
$$
     (u-qm)^2\le C q^3(u+qm),\qquad
     (u-qm_2)^2\le C q^3(u+qm_2).
$$
The first implies $u=q^2+O(q^{5/2})$, the second $q m_2=q^2+O(q^{5/2})$. Equation (A4) gives $v_*=q^2/2+O(q^{5/2})$, as asserted in (A2) after halving.
