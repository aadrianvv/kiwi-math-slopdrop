# The full low-temperature density crossover in one-dimensional FA-1f

Research draft. This companion to [ALL.md](ALL.md) concerns actual numbers of infections at deterministic positive times. Closed-set convergence alone does not even exclude a diverging number of microscopic infections collapsing onto a single point. We use a time-dependent gap cost to prove that no first moment is lost.

## 1. Statement

In the standard one-clock-per-site one-dimensional FA-1f model put $A_s=\{i:\eta_s(i)=1\}$ with infection probability $q$, and
$$
               \nu^q_t=\sum_{i\in A_{t/q^3}}\delta_{qi},
                   \qquad \nu^K_t=\sum_{x\in\xi^K_t}\delta_x .
$$
Here $\xi^K$ is the Brownian-net point set of [ALL.md](ALL.md), started from a closed set $K$. At each deterministic positive time it is locally finite. Suppose $qA_0\to K$ in law in the local Fell topology, with the driving clocks and Brownian net independent of their respective initial states. Then for any finite list of times $t_q\to t>0$ the counting measures $\nu^q_{t_q}$ converge jointly in distribution, in the vague topology, to the corresponding $\nu^K_t$. Moreover
$$
                   E \nu^q_{t_q}(f)\longrightarrow E\nu^K_t(f)       \tag{D1}
$$
for every continuous compactly supported $f$, and also for indicators of bounded intervals. This is not counting-measure path convergence.

In particular, start with **all sites infected**, or from any translation-invariant initial laws for which $q A_0\to\mathbb R$ in law (for example, independent infections of density $r_q$ with $r_q/q\to\infty$). For $t_q\to t>0$,
$$
       \frac{\mathbb P(0\in A_{t_q/q^3})}{q}
                 \longrightarrow
                  \frac{e^{-t/4}}{\sqrt{\pi t}}+
                                      \Phi(\sqrt{t/2}),             \tag{D2}
$$
where $\Phi$ is the standard normal CDF. Indeed apply (D1) on a unit interval and use translation invariance. The formula on the right is the **known Brownian-net density** [Sun–Swart, Proposition 1.12, (1.28)](https://arxiv.org/pdf/math/0610625#page=14) under the space-time change $x\mapsto 2x,\ s\mapsto4s$ taking their extreme drifts $\pm1$ to $\pm1/2$. The assertion here is the microscopic FA-1f convergence to it. For the earlier effective diffusion and coalescence picture see [PAIR.md, §1](PAIR.md), in particular [Mayer et al.](https://arxiv.org/pdf/cond-mat/0508686#page=2). [Mayer–Sollich, Eq. (7)](https://arxiv.org/pdf/cond-mat/0702618#page=5) use the related additive constraint (double rate with two infected neighbors); [pp. 7–8](https://arxiv.org/pdf/cond-mat/0702618#page=8) explicitly discuss the onset of branching and the equilibrium scale but focus their aging calculation on the earlier regime. Formula (D2) is a crossover on the $q^{-3}$ time scale, not an assertion of uniform relative error all the way down to scaled time zero.

## 2. A backward gap cost

Use original time in §§2–3. Write $p=1-q$, $\mathcal A$ for the unscaled generator and $w_i=w(q i)$, $w(u)=\exp(-\sqrt{1+u^2})$. Use the weighted counts $N_w,P_w,B_w,U_w$ from [ALL.md, §2](ALL.md), respectively of infections and words $11,101,111$ with the weight at the leftmost site. In particular,
$$
 \mathcal A P_w\le C q N_w-2pP_w,\qquad
 \mathcal A U_w\le q e^{2q}(B_w+2P_w)-3p U_w.                      \tag{D3}
$$
These follow by counting births and deaths, since weights within two sites have ratio at most $e^{2q}$.

Take a large absolute constant $R_0>2$ to be fixed, a small absolute $\alpha>0$, and for a remaining original time $s$ let
$$
       R=R(s)=\sqrt{R_0^2+\alpha q s},\qquad
       v_s(z)=1-\left(1-\frac{z+R_0-1}{R(s)}\right)_+^2
                          \quad (z\ge1).
$$
Use this only for $qR\le1$. For each finite gap, namely a maximal healthy interval of length $\ell\ge1$ between infections, write $x$ for its left tip and use
$$
     X=x-pY_1^{\rm left}/2,\quad W=w(q X),\quad
     Z=\ell+\tfrac p2(Y_1^{\rm left}+Y_1^{\rm right}),
$$
with the bits behind the two tips as in [ENTRANCE.md, §2](ENTRANCE.md). Assign this gap cost $W v_s(Z)$. If there is a rightmost infection assign its right exterior gap cost $W$, with the same definition of its corrected tip. Denote the sum by $F_s$ and set
$$
      H_s=F_s+\frac{4R_0}{5R}U_w+\frac{Dq}{R}P_w
$$
for a further constant $D>0$. Let $S_s$ be the sum of weights **at the left tip** over finite gaps with
$\ell\ge2$ and $Z+R_0-1\le R$. We prove, for fixed appropriate constants and all small $q$,
$$
  (\mathcal A-\partial_s)H_s
              \le\frac{Cq^2}{R}N_w
                         -\frac{c q}{R^2}(S_s+B_w).                 \tag{D4}
$$

**Gaps of length at least two.** By (E5) of [ENTRANCE.md](ENTRANCE.md), $\mathcal A Z=-2q^2+(p^2/2)\sum Y_1Y_2$, summing over the two tips. The function $v_s$ is increasing concave with derivative at most $2/R$. When $Z+R_0-1\le R$, both inward births have rate $q$, decrease $Z$ by at least $1/2$, and their tangent remainders are minus the squared increment divided by $R^2$. Elsewhere use concavity. Since
$$
   0\le-\partial_s v_s(z)\le
             \frac{\alpha q}{4R^2}\mathbf1_{\{z+R_0-1\le R\}},
$$
for fixed small $\alpha$ this gives a negative term $-c q S_s/R^2$ in the summed drift, with positive costs at most $C U_w/R$. Indeed an active derivative occurs only for gaps of length at most $R$, so even the other endpoint has comparable weight. Distinguish $W$ from $w_x$ by a factor $e^{O(q)}$. Exactly as for (L4) of [ALL.md](ALL.md), moving the weight costs at most
$$
                  C W(q^3+q^2Y_1+qY_1Y_2)
$$
per unit time using the left tip, and the cross term at most $C W q(q+Y_1)/R$. The weight estimate applies also to the right exterior gap. Thus the additional costs are at most $C(q^2N_w+qP_w+U_w)/R$ since $qR\le1$. The constants here do not depend on $R_0$.

**Length one and new gaps.** At length one, the closing birth at rate $q$ removes the whole cost. Here $v_s(Z)\ge R_0/R$ since $Z\ge1$ and $1-(1-u)^2\ge u$ for $0\le u\le1$. The remaining drift of $Z$ is at most $C(q+\sum Y_1Y_2)$ by the length-one calculation in [ENTRANCE.md, §2](ENTRANCE.md). Apply the tangent inequality and the bound on $-\partial_s v_s$. For weight changes in the nonclosing transitions use the crude absolute rate bound $C W q(q+Y_1)$ multiplied by at most $C(R_0+1)/R$, since $Z$ stays bounded on such a step. New length-one gaps are born by healing the middle of $111$, and cost at most $2(R_0+1)W/R$, where $W$ is within a factor $e^{2q}$ of that triple's leftmost weight. Together the estimates give
$$
 \begin{split}
  (\mathcal A-\partial_s)F_s\le {}&
     -\frac{c q}{R^2}S_s
     +\frac{C_{R_0}}R(q^2N_w+qP_w)\\
   &+\frac{C-R_0e^{-2q}}R qB_w
     +\frac{C+2(R_0+1)e^{2q}}R U_w ,
 \end{split}                                                       \tag{D5}
$$
where the last two $C$'s are independent of $R_0$. Simultaneous effects on several gaps are summed; no independence of gaps is used.

Apply (D3) to $4R_0 U_w/(5R)$. Its leading negative term on $U_w$ has coefficient $12pR_0/5$ versus $2(R_0+1)e^{2q}+C$, and its charge to $qB_w$ is $4R_0 e^{2q}/5$ versus $R_0 e^{-2q}-C$, all divided by $R$. Differentiating $1/R$ costs only a relative $\alpha q/(2R^2)$. Choose $R_0$ large and $q$ small to leave negative coefficients on both. Finally use (D3) on $DqP_w/R$ with $D$ sufficiently large to absorb the positive $qP_w/R$ terms, at cost $Cq^2N_w/R$. This proves (D4), including a stronger $-c q B_w/R$ term if desired.

Two elementary comparisons will matter:
$$
 \begin{aligned}
          H_s&\le C/(q R),\\
 e^{-q}(N_w-P_w)&\le H_0,\qquad
          H_s\le e^q N_w+C P_w.                                   \tag{D6}
 \end{aligned}
$$
For the first use $v_s(Z)\le C\min(\ell/R,1)$, charging the first $\min(\ell,\lfloor R\rfloor)$ disjoint healthy sites as in (L4), and allow one exterior gap; $U_w,P_w\le N_w\le C/q$. For the second, $v_0=1$ and infections that do not start any rightward gap are precisely the left sites of adjacent pairs. The upper bound uses $v_s\le1$ and $U_w\le P_w$.

These calculations can first be made for finite starting sets and then integrated and passed to arbitrary starts by graphical truncation at fixed $q$ as in [ALL.md](ALL.md). For fixed $q$, all weighted sums are uniformly bounded. At a given left tip, a next infection sufficiently far to the right gives the same cost as the exterior because $v_s$ saturates; for bounded horizons this cutoff can be taken finite uniformly in $s$. Thus the sums in the integrated inequalities converge by local agreement and summable weights.

## 3. Deterministic-time bounds

Put $n(u)=E N_w(u)$ and $b(u)=E P_w(u)$ in original time. From (D3),
$$
             b(u)\le(C/q)e^{-u}
                         +C q\int_0^u e^{-(u-v)} n(v)\,dv .
$$
For $u\le h_0/q^3$ with small absolute $h_0>0$ we have
$$
                         n(u)\le C/(qR(u)).                         \tag{D7}
$$
Indeed use (D4) with remaining time $u-v$ at time $v$, discard the negative term and apply (D6) at both ends. The result is
$$
             n(u)\le b(u)+\frac{C}{qR(u)}
                       +C q^2\int_0^u\frac{n(v)}{R(u-v)}\,dv .
$$
Take the supremum of $qR(u)n(u)$ through $h_0/q^3$, finite at fixed $q$. The first term costs a bounded constant plus $Cq$ times this supremum since $R(u)/R(v)\le C\sqrt{1+u-v}$. The integral costs at most the supremum times
$$
        Cq^2 R(u)\int_0^u\frac{dv}{R(v)R(u-v)}
                       \le C q R(u)\le C(q+\sqrt{h_0}),
$$
using $R(v)\ge\sqrt{\alpha q v}$ and the finite beta integral. Take $h_0$ and then $q$ sufficiently small and absorb. This proves (D7). Applying it on a final time interval of length $h_0/q^3$ gives, uniformly for all original times $u\ge a/q^3$ with any fixed $a>0$,
$$
                        n(u)\le C_a,\qquad b(u)\le C_a q.           \tag{D8}
$$
For the latter inequality split the exponentially weighted integral at $a/(2q^3)$.

Now write $m_q(t)=E\nu^q_t(w)=n(t/q^3)$ in scaled time. Integrate (D4) over a final interval of length $h/q^3$ for $0<h\le h_0$, $t-h\ge a$. Using (D6), (D8), and
$\int_0^{h/q^3} q^2/R(s)\,ds\le C\sqrt h$, we obtain
$$
 m_q(t)+c\int_0^h
    \frac{E[(S_{u/q^3}+B_w)(A_{(t-u)/q^3})]}
                      {q^2 R(u/q^3)^2}\,du
                  \le m_q(t-h)+C_a(\sqrt h+q).                     \tag{D9}
$$
The coefficient of the earlier mean is **one**: the weight distortions $e^{O(q)}$ have been included in $C_a q$ using (D8). The denominator in the dissipation integral is $q^2 R_0^2+\alpha u$.

## 4. Excluding lost microscopic mass

Put $m(t)=E\nu^K_t(w)$. It is finite and continuous at every positive time. Here are details so continuity of point counts is not inferred from closed-set continuity alone. Couple on a common Brownian net with the start from the entire line. The latter point set contains the former, and at each deterministic positive time has intensity given by the continuous function on the right of (D2), by [Sun–Swart (1.28)](https://arxiv.org/pdf/math/0610625#page=14). For any deterministic $t_j\to t>0$ the full-start weighted count has liminf at least its limiting-time value almost surely, by local Fell continuity applied to any finite collection of distinct points with disjoint neighborhoods. Since the expectations converge by the formula, convergence holds in $L^1$: the negative part of the difference tends to zero by dominated convergence and the expectations of the differences tend to zero. In an almost surely converging subsequence, on each bounded interval with deterministic rational endpoints, the full-start point counts must therefore converge. Indeed any extra points there have weights bounded below and cannot be canceled by loss elsewhere, by the same lower bounds on each of arbitrarily many other disjoint neighborhoods. No rational endpoint is occupied at a prescribed time, by the intensity formula. With only one full-start point near each limiting one, the nested subsets also have convergence of the point counts there by local Fell continuity. Thus their compactly supported continuous integrals converge in probability, and in mean by domination by the uniformly integrable full-start weighted counts on bounded intervals, up to a constant. The expected $w$-tails outside large intervals are uniformly small by the full-start intensity. This proves continuity of $m$.

By [ALL.md, (L1)](ALL.md), for any $t_q\to t>0$, local Fell convergence at these times gives
$$
                           \liminf_{q\to0}m_q(t_q)\ge m(t).
$$
For instance represent the converging sets almost surely and use the same finite-point lower bound and Fatou's lemma. Suppose on a subsequence that $m_q(t_q)\ge m(t)+\epsilon$ for some $\epsilon>0$. By (D9), first dropping the dissipation, and continuity of $m$, we may take $0<h\le h_0$ sufficiently small that for every $0<u<h$,
$$
                       \liminf_{q\to0}m_q(t_q-u)
                                  \ge m(t-u)+\epsilon/2            \tag{D10}
$$
on that subsequence. Here choose $a>0$ with $t_q-h\ge a$ eventually.

Fix such a $u$. At scaled time $t_q-u$ each infection contributes its site weight either to $P_w$, $B_w$, $S_{u/q^3}$ or a remainder. The remainder consists of the possible last infection and left tips of gaps with $Z+R_0-1>R(u/q^3)$. These remainder sites are mutually separated in scaled space by at least $\tfrac12\sqrt{\alpha u}$ for all small $q$, since the next infection after each such site, if any, is at least that far away. Hence their expected total weight has limsup at most $m(t-u)$. To verify this, represent the local Fell convergence at $t_q-u$ almost surely. For fixed $u$ the separated points have a deterministic summable weight bound, including a uniformly vanishing tail by packing. On any bounded closed interval, every subsequential collection of limits of the separated points consists of distinct points of the limiting infection set. This bounds the limsup of their weight by the limiting total weight, and the deterministic bound permits passage to expectations.

Now $E P_w=O_a(q)$ by (D8). Thus (D10) forces
$$
  \liminf_{q\to0}
      E[(S_{u/q^3}+B_w)(A_{(t_q-u)/q^3})]\ge\epsilon/2
                     \qquad(0<u<h).
$$
Fatou's lemma shows that the integral in (D9) at $t_q$ has liminf at least $\int_0^h\epsilon/(2\alpha u)\,du=\infty$, contradicting (D8)–(D9). This proves
$$
                              m_q(t_q)\longrightarrow m(t).        \tag{D11}
$$

Finally represent the joint closed-set convergence at the finitely many indicated times almost surely. By (D11) and the liminf property, each total weighted count converges in $L^1$ as above. Along an almost surely convergent further subsequence this forces local point-count convergence on bounded intervals avoiding limiting endpoints, by the disjoint-neighborhood argument just used for the full Brownian net. It follows that the counting measures converge jointly in distribution and their integrals of compactly supported continuous tests converge in mean under the representation, by uniform integrability. Deterministic interval endpoints are unoccupied almost surely by full-start domination. This proves (D1) and the other claims.
