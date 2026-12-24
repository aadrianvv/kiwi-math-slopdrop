# Scaling limit of the biased annihilating branching process

Research draft. This is the low-parameter, long-time limit of the process of [BAB.md](BAB.md), not its fixed-parameter complete-convergence theorem. The proof uses [PAIR.md](PAIR.md), [NET.md](NET.md), [ENTRANCE.md](ENTRANCE.md) and [ALL.md](ALL.md) with the rate changes below. We also transfer the deterministic-time moment result of [DENSITY.md](DENSITY.md).

## 1. Swart's Conjecture 1.7

Use the biased annihilating branching process (BAB) on the line in the exact clock of [Swart, Banff notes, (1.4)](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=6). Write $q$ for his $p$, and $p=1-q$. At rate one a site chooses a uniform nearest neighbor; only if that neighbor is occupied, the site refreshes to occupied with probability $q$ and to healthy with probability $1-q$. Let $A_s$ be the occupied sites. Take $\mathrm{Cl}(\mathbb R)$ with the local Fell topology of [ALL.md](ALL.md), including the empty set.

**Theorem.** If $(q/2) A_0\Rightarrow K$ in this space, then as $q\downarrow0$,
$$
       \big((q/2) A_{8t/q^3}\big)_{0\le t\le T}
             \ \Longrightarrow\ (\mathcal X^K_t)_{0\le t\le T}       \tag{C1}
$$
in Skorokhod space on every compact time interval. The limit is the branching-coalescing point set of the **standard** Brownian net (diffusion variance one, extreme drifts $\pm1$), started in $K$. Driving randomness is independent of the respective initial states.

This is [Swart, Conjecture 1.7, p. 18](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=18), with convergence specified for every locally convergent initial state, including convergence in law. See also the universality question in [Sun–Swart, §1.11](https://arxiv.org/pdf/math/0610625#page=17). It is not a claim on the full collection of paths or on Conjecture 5.8 concerning a covering process. In particular the convergence results for additive *branching-coalescing random walks*, including [Sun–Swart, Proposition 8.4](https://arxiv.org/pdf/math/0610625#page=52) and [Sun et al., *Universality of the Brownian net*](https://arxiv.org/abs/2401.09370), are not used as convergence of the BAB itself. BAB has neither direct random-walk jumps nor a superposition rule for initial sets.

In the proof work with the faster process $B_s=A_{2s}$: refresh at the number of occupied neighbors, represented by rate-two site clocks inspecting a uniformly chosen neighbor. For comparing this process with the indicator-rate proofs we call occupied sites infections. We will prove the same limit (L1) as in [ALL.md](ALL.md) for $q B_{t/q^3}$, with drift parameters $\pm1/2$. Applying that result with start $2K$, then halving space and accelerating time by four, gives (C1).

## 2. A finite-seed pair and its singleton occupation

This section proves (B1), (B2) and the joint occupation convergence in (B10) of [PAIR.md](PAIR.md) for the faster process under the same finite-start assumptions there. Use an oriented exterior front $x$ (positive outward) and its bits $Y_i$ behind. Set $Z=x-pY_1/2$, $W=Y_1Y_2$ and $J=(1-Y_1)Y_2$. The generator $\mathcal A$ satisfies
$$
 \begin{aligned}
 \mathcal A Y_1&=2(q-Y_1)+qJ,\qquad
 \mathcal A Z=q^2-\tfrac12 pqJ,\\
 \mathcal A W&=2qY_2+2qY_1+qY_1Y_3-4W-qWY_3 .
 \end{aligned}                                                       \tag{C2}
$$
In fact advances and retreats have rates $q,pY_1$, and the first two sites behind the front refresh at rates $1+Y_2$ and $Y_1+Y_3$. Thus the bracket rate of the martingale part of $Z$ is the first line of (B4) there with the final term multiplied by $1+Y_2$; in particular
$$
                     a_Z=\tfrac12(q+Y_1)
                          +O(q^2+qY_1+W+qJ).                        \tag{C3}
$$
It is bounded above by $C(q+Y_1)$.

Write $T=t_*/q^3$ for this section, and let $D$ denote the ordinary span. By summing the two outward corrected drifts and using nonnegativity of the corrected span as in (B5), $E D_T\le C/q$ and $q E\int_0^T J\,ds\le C/q$ on each side. The first-bit identity gives $E\int_0^T Y_1\,ds\le C/q^2$. Since the last line of (C2) is bounded above by $2qJ+3qY_1-(4-2q)W$, we also have $E\int_0^T W\,ds\le C/q$.

The path entropy comparison (B6) holds without change: the extra site-rate factor is the same on a flip and its reverse, the exterior fronts move at the old rates and we have the required terminal span bound. In place of the single current in (B7), use two antisymmetric signed currents, one at a time:

* When $Y_1=1$, count a flip of site two behind the front, with sign positive for infection and negative for healing, weighted by $1/(1+Y_3)$.
* When $Y_2=1$, count a flip of site one behind the front with the same sign convention, weighted by $1/2$.

In both cases the indicated front, conditioning bit and weight are unchanged on the flip. The weights divide by the actual refresh rate, so the respective predictable drifts are $Y_1(q-Y_2)$ and $Y_2(q-Y_1)$. The expected integrated rates of relevant jumps are bounded by $C E\int_0^T(qY_1+W+qJ)\,ds\le C/q$. The same two signed exponential estimates of [PAIR.md, §3](PAIR.md) apply since the jumps have magnitude at most one. They give
$$
    \sup_{s\le T} q E\left|\int_0^s Y_i(q-Y_j)\,du\right|
                  \longrightarrow0\qquad (i,j)=(1,2),(2,1).
$$
Integrating the first identity of (C2) as in (B8), then using first one current and then the other, gives in probability uniformly on $[0,t_*]$,
$$
             q^2\int_0^{t/q^3}Y_1\,ds\ \longrightarrow t,\qquad
             q  \int_0^{t/q^3}W\,ds\ \longrightarrow t,\qquad
             q^2\int_0^{t/q^3}J\,ds\ \longrightarrow t .
$$
Indeed the first-bit martingale has bracket rate bounded by a constant, and for the last limit $Y_2=J+W$. Uniformity follows by monotonicity of the nonnegative integrals. Thus (C2)–(C3) give the same scaled drifts and brackets as before.

The cross-bracket calculation (B9) changes only at span two: the middle refresh term is doubled. Its scaled integral is still negligible since the $101,111$ indicators of span two are bounded respectively by $J,W$. The singleton and dimer rates, including $\mathcal A I_0=2p I_1-2q I_0$, are unchanged. Thus (B10) and the identification of the joint limit in [PAIR.md, §6](PAIR.md) follow identically, in particular the convergence of the *microscopic singleton occupation* needed for merging seeds.

## 3. Equilibrium and distinct finite macroscopic seeds

In [NET.md, §§2–4](NET.md), use $a=b=1,c=2$, so $\kappa=1$. The resolvent estimates and (N9) there already cover these rates, and the identification via empty tests uses only the common comparison process. Thus the stationary finite-dimensional convergence holds unchanged. In §5 of that proof detailed balance still holds, and the total birth rate in a window is bounded by $2q$ times the infection count in the enlarged window. The compensator and backward-martingale bounds therefore give the same path tightness.

For §6.1 there, use (C2), the bracket bound $C(q+Y_1)$ and $\mathcal A Y_1\le3q-2Y_1$. The exponential calculation for $Z+C_*\lambda Y_1$ now gives the same upper bound $C(\lambda q^2+\lambda^2 q)$ for the generator of its exponential with parameter $\lambda$, divided by that exponential. Indeed the nonpositive drift correction $-pqJ/2$ may be dropped; the $-2Y_1$ term still absorbs the quadratic remainder. Hence (N10) holds. In §§6.2–6.3 the disjoint-clock coupling applies verbatim until configurations are within two sites, and the isolated singleton/dimer-path conductances of (N11) are unchanged. All box processes use the additive constraint with healthy exterior. These facts give (N1) from distinct finite macroscopic seeds.

## 4. Uniform entrance estimates

For [ENTRANCE.md](ENTRANCE.md) and [ALL.md](ALL.md) we need both the unweighted ($w_i=1$ for finite configurations) and the weighted counts there, $w_i=\exp(-\sqrt{1+(qi-z)^2})$. Use $N_w,P_w,B_w,U_w$ for the weights of infections and the words $11,101,111$ with leftmost weight. In this section $B_w$ is a word count, not the time-indexed process.

**Cluster replacement.** The death-harmonic formulas for the indicator constraint need not apply. Instead, by counting transitions,
$$
 \begin{aligned}
 \mathcal A P_w&\le CqN_w-2p P_w,\qquad
 \mathcal A U_w\le 2qB_w+CqP_w-4p U_w,\\
 \mathcal A(N_w-P_w)&\le -2q B_w+2p U_w+C(q^2N_w+qP_w).            \tag{C4}
 \end{aligned}
$$
A triple loses its center at rate $2p$ and either end at least at rate $p$; creating a middle uses $101$ at rate $2q$, and creating an end requires a pair. For the last inequality, $N_w-P_w$ counts rightmost sites of occupied runs. Filling $101$ merges runs, losing its left weight at rate $2q$, and healing the middle of $111$ gains its left weight at rate $2p$. Remaining changes simply move a rightmost site by one at a right extension or shrinkage, costing $Cq$ times the weight, with shrinkage requiring an adjacent pair. Hence
$$
   \mathcal A (N_w-P_w+\tfrac34 U_w)
              \le C(q^2 N_w+qP_w)-c(qB_w+U_w)
$$
for small $q$. This potential is nonnegative and bounded by $2 N_w$. Integrating the pair estimate and this inequality gives exactly (E3) and (L3), respectively. The unweighted span bound (E4) follows from (C2).

**Gap costs.** Gaps still neither merge nor split. For gap length $\ell\ge2$ and corrected length $Z_{\rm gap}$ from [ENTRANCE.md, §2](ENTRANCE.md), (E5) becomes
$$
         \mathcal A Z_{\rm gap}=-2q^2+\tfrac12 pq\sum_{\rm tips}J.
                                                                    \tag{C5}
$$
Each $J$ is a $101$ touching the tip on its exterior side. At length one, ignoring the closing birth of rate $2q$, each tip contributes
$$
    p Y_1(1-p/2+pY_2/2)+(p/2)(1+Y_2)(q-Y_1)
             =\tfrac{pq}2(1+Y_1+Y_2-Y_1Y_2)\le Cq .
$$
New gaps are born at rate $2pU$ in the unweighted notation. At length at least two the two inward births have the same rates and decreases as before. Thus (E6) holds with another constant, charging the positive part of (C5) to $q B$. For (L4) the left-tip weight $\widetilde W=w(q Z-z)$ (where $w(u)=\exp(-\sqrt{1+u^2})$ and $Z$ is the corrected left-tip position) has
$$
       |\mathcal A\widetilde W|
               \le C\widetilde W(q^3+q^2Y_1+q^2J)
$$
by (C2)–(C3) for length at least two. Multiplication by $M\le1/q$ therefore gives the same total error bound in (L4), using $qJ$ in place of $Y_1Y_2$. Right-tip costs only arise for bounded scaled lengths as there, and the cross term is unchanged in order. At length one the bounded weight-change cost has the same bound since the relevant jump rate stays bounded by $C(q+Y_1)$. Consequently (E7)–(E8) and (L2), (L5) follow by precisely the same count decompositions and absorption.

**Tip estimates and restart.** During an excursion of length at least two, as well as for an exterior front, the absolute corrected drift is at most $q^2+qJ$. Thus on the early slab of length at most $q^{-3/2}$ it has deterministic integrated bound $O(q^{-1/2})=o(q^{-1})$, without even needing the auxiliary triple martingale. Bounded jumps and bounded relevant rates give the same exponential estimate for the position martingale. On the later slab, in the sums of absolute drift bounds for (E9) and (L6), use $q B_w$ in place of $U_w$ for the sum of the new $qJ$ terms; for the clipped position $h(qZ)$ the drift cost is now $C_R w(qx)(q^3+q^2Y_1+q^2 J)$. The pair bracket bound is unchanged. Thus all conclusions of [ENTRANCE.md, §3](ENTRANCE.md) and [ALL.md, §3](ALL.md) hold, with the doubled potential clock rates in graphical estimates.

Now [ENTRANCE.md, §4](ENTRANCE.md) applies to give convergence from arbitrary compactly converging finite starts. In particular the random-time singleton reduction for bounded groups uses §2 above, the uniformly separated-seed convergence uses §3, and the arbitrary-count restart uses the restored (E8)–(E9). The outward bound of §3 above gives the same ordinary Hausdorff upgrade.

For arbitrary initial sets, the simultaneous barriers (L7) of [ALL.md, §4](ALL.md) use only (i) the drift upper bound $q^2$, the bracket bound $C(q+Y_1)$ and a first-bit drift at most $3q-Y_1$, (ii) the rate-$q$ inward birth with corrected displacement at least $1/2$ for a foremost tip, and (iii) locality. For (ii), choose the clock mark inspecting that tip and refreshing to occupied, of total rate $q$. For a tied tip the same mark works, whereas for a trailing tip the site of the mark cannot be its next birth. Thus the no-cancellation check remains valid even though a site now uses a random inspected neighbor. Equations (L8)–(L9) and the bracket and overlap estimates, including the unlocalized small corrections at repeated gaps, hold with the same orders. Applying [ALL.md, §5](ALL.md) to the random-time truncation proves (L1) for the faster process, and hence (C1) as explained above.

## 5. Deterministic-time counts and means

This section is not needed for (C1). The conclusions of [DENSITY.md](DENSITY.md) also hold for the faster process $B_s$. In particular for translation-invariant dense starts there,
$$
          \frac{\mathbb P(0\in A_{8t_q/q^3})}{q}
                     \longrightarrow
               \frac{e^{-t}}{2\sqrt{\pi t}}+\Phi(\sqrt{2t}),
                       \qquad t_q\to t>0,                           \tag{C6}
$$
where $\Phi$ is the standard Gaussian CDF. Here one uses the faster process at $4t_q/q^3$. Its additive facilitation rate is the one in [Mayer–Sollich, Eq. (7)](https://arxiv.org/pdf/cond-mat/0702618#page=5), whose [pp. 7–8](https://arxiv.org/pdf/cond-mat/0702618#page=8) discuss the onset of branching and focus on earlier times.

For precision the following changes restore the dissipation estimate (D4), after which §§3–4 there apply without further change. Use the notation of (D3)–(D6), and put $v_*=v_s(1)$, so $R_0/R\le v_*\le 2R_0/R$. Take
$$
             H_s=F_s+\tfrac34 v_* U_w+(Dq/R) P_w
$$
in place of the potential there. At gap length at least two the curvature gain in (D5) is unchanged and (C5) and the moving-weight estimate above charge $Cq B_w/R$ instead of $C U_w/R$ for the tip drift error. The length-one nonclosing contribution is at most $C q B_w/R$ plus the former weight-change cost by the exact expression after (C5). Closings now give at most $-2q e^{-2q}v_*B_w$, and newly created gaps cost at most $2p e^{2q}(v_*+2/R)U_w$ since $1\le Z_{\rm gap}\le2$ on creation and $v_s$ has derivative at most $2/R$. Adding the triple correction and using (C4) produces the additional terms
$$
          \tfrac32 q v_* B_w -3p v_* U_w+
                      C q v_* P_w + C q U_w/R^2.
$$
The last term bounds the time derivative. Thus the leading negative coefficients on $q v_* B_w$ and $v_* U_w$ persist for $R_0$ sufficiently large and $q$ small, since the errors $C/R$ in their coefficients before factoring out $v_*$ cost at most $C v_*/R_0$. The $P_w$ correction absorbs the positive $q P_w/R$ terms by taking $D$ large, leaving precisely (D4) up to constants. Both comparisons (D6) still hold, as does the pair inequality in (D3). This verifies the claimed transfer.
