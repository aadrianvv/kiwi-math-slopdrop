# A sticky Brownian pair from the low-temperature FA-1f process

Research draft. This companion uses only the model definition from [PROOF.md](PROOF.md), not the stationary-front estimates or CLT. In particular the starting state can consist of a **single infection**. We study the two extremes, not the full set of infections or a path ensemble.

## 1. Statement

Run the one-dimensional FA-1f process on $\mathbb Z$: independently at rate one each site refreshes to an infection with probability $q$, otherwise to healthy, if it has at least one infected nearest neighbor. Put $p=1-q$. Write $A_s$ for the infection set, $L_s=\min A_s$, $R_s=\max A_s$. As $q\downarrow0$ start from deterministic finite nonempty sets with
$$
       (q L_0,q R_0)\longrightarrow(l,r),\qquad
                    q|\log q|\,|A_0|\longrightarrow0 .
$$
This includes any bounded number of infections with convergent rescaled extremes.

**Theorem.** In Skorokhod space on each bounded time interval,
$$
           \big(q L_{t/q^3},q R_{t/q^3}\big)_{t\ge0}
                              \Longrightarrow (\mathcal L_t,\mathcal R_t)_{t\ge0}.
                                                                    \tag{B1}
$$
The continuous limit starts at $(l,r)$, stays ordered $\mathcal L\le\mathcal R$, and has Brownian martingale parts of unit variance, drifts $-1/2,+1/2$ respectively, and
$$
             d\langle\mathcal L,\mathcal R\rangle_t
                         =\mathbf1_{\{\mathcal L_t=\mathcal R_t\}}\,dt .
                                                                    \tag{B2}
$$
Equivalently, they use independent Brownian noises apart and a common Brownian noise together. This sticky left-right law is classical: see [Sun–Swart, *The Brownian net*, (1.11) and Proposition 2.1](https://arxiv.org/pdf/math/0610625#page=19) after rescaling. The claim here is its emergence from the ordinary one-clock-per-site FA-1f model, not from an additive branching-coalescing random walk. The proof uses reversibility on the **whole finite-set space** and an entropy comparison of entire trajectories, not stationarity at the front.

The physical picture of mobile excitations undergoing effective diffusion, branching and coalescence at low temperature predates this argument. In particular [Mayer–Léonard–Berthier–Garrahan–Sollich, pp. 1–2](https://arxiv.org/pdf/cond-mat/0508686#page=2) discuss the effective rates and use diffusion coefficient $D=c/2$ at excitation density $c$ in their one-dimensional diffusion-limited pair coalescence calculation. This corresponds to the same leading variance rate as here. Their aging calculation neglects branching on times much smaller than $c^{-2}$; (B1) is instead a process limit from sparse finite seeds on the $q^{-3}$ scale, retaining the separation and contact dynamics.

## 2. Drift and a priori costs

The chain of finite nonempty sets stays in that space: the last infection cannot heal, and on bounded intervals births at the two outer boundaries have bounded combined rate, so there is no explosion. Use $Y_i^R=\mathbf1_{\{R-i\in A\}}$, $Y_i^L=\mathbf1_{\{L+i\in A\}}$ for $i\ge1$, suppressing time. Set
$$
                  Z_R=R-pY_1^R/2,\qquad Z_L=L+pY_1^L/2 .
$$
In outward coordinates (that is $Z_R$ or $-Z_L$), write $Y_i$ for the corresponding indicators. A new outer infection appears at rate $q$, the front retreats at rate $pY_1$, and the first site behind it refreshes at rate one. Hence the generator, here denoted by $\mathcal A$, satisfies
$$
             \mathcal A Y_1=2(q-Y_1)+pY_1Y_2,\qquad
             \mathcal A Z_{\rm out}=q^2-\tfrac{p^2}2Y_1Y_2.         \tag{B3}
$$
These statements hold even for a singleton, reading the sites beyond it as healthy. The instantaneous bracket for the corrected front's martingale is
$$
 \begin{split}
  a_{\rm out}={}&q(1-\tfrac p2+\tfrac p2Y_1)^2
       +pY_1(1-\tfrac p2+\tfrac p2Y_2)^2
       +\tfrac{p^2}{4}\big(q(1-Y_1)+pY_1\big)\\
   ={}&\tfrac12(q+Y_1)+O(q^2+qY_1+Y_1Y_2).                        \tag{B4}
 \end{split}
$$

Fix $t_*>0$ and put $T=t_*/q^3$. All bounds below are for small $q$, with constants allowed to depend on $t_*$ and a uniform bound on $q(R_0-L_0)$. Since $0\le Z_R-Z_L\le R-L\le Z_R-Z_L+1$, the two drifts in (B3) imply
$$
       \mathbb E(R_T-L_T)\le C/q,\qquad
       \mathbb E\int_0^T Y_1Y_2\,ds\le C/q
                   \quad\text{for each side}.
$$
The first identity of (B3) then gives
$$
              \mathbb E\int_0^T Y_1\,ds\le C/q^2.                   \tag{B5}
$$
All uses of Dynkin's formula for these positions are justified by bounded jump sizes and rates of relevant moves.

## 3. Finite-time entropy under reversal

Let $P$ be the forward path law through $T$, $\nu_T$ its terminal law, and $Q$ the time reversal of a fresh path of the same dynamics run from $\nu_T$ for time $T$, with the usual convention at jumps. Detailed balance holds for the positive weights
$$
                   w(A)=(q/p)^{|A|}.
$$
Although not normalizable, these weights give an exact path likelihood:
$$
         \frac{dP}{dQ}=\frac{w(A_T)}{w(A_0)\nu_T(A_T)}
                             \quad P\text{-almost surely}.
$$
Indeed the waiting factors cancel, every path has only finitely many jumps, and the ratio of each pair of forward and reverse jump rates equals the ratio of the weights of the new and old states. The initial state of $P$ is prescribed; the likelihood is zero on reversed trajectories with a different initial state. In particular
$$
          D(P\|Q)=-\log w(A_0)+\mathbb E\log\frac{w(A_T)}{\nu_T(A_T)}
                             =o(q^{-1}).                          \tag{B6}
$$
For the upper bound, the entropy of the two terminal endpoints is $O(\log(2+T))$: each has expected absolute displacement at most $T$, and one can compare with a two-sided geometric law of scale $1+T$ centered at the initial position. Conditional on the two endpoints, the expected log weight minus log conditional probability is bounded by the log of the sum of the compatible weights. This is at most $(R_T-L_T+1)\log(1+q/p)$, with bounded expectation by §2. The entropies here are finite, since the conditional support given the endpoints has log size at most $(R_T-L_T+1)\log2$. The initial term is $o(q^{-1})$ by hypothesis. This proves (B6).

For either front use the signed current $J_s$ counting actual flips of the site **two steps inward from that front**, only when $Y_1=1$, with sign $+1$ for infection and $-1$ for healing. These moves preserve that front and $Y_1$, even when the other front moves; hence the current is antisymmetric under reversal. Its predictable drift and total jump rate are respectively
$$
                b=Y_1(q-Y_2),\qquad
                a=Y_1\big(q(1-Y_2)+pY_2\big).
$$
In particular $\mathbb E_P\int_0^T a\,du\le C/q$ by §2.

For any $0\le s\le T$ and $|\lambda|\le1$, the compensated jump exponential gives
$$
 E_P\exp\{\lambda(J_s-\int_0^s b\,du)-C\lambda^2\int_0^s a\,du\}\le1 .
$$
This follows from $e^{\pm\lambda}-1\mp\lambda\le C\lambda^2$ and the two signed rates. Applying the very same estimate to the interval $[T-s,T]$ of the forward chain used to define $Q$ yields
$$
 E_Q\exp\{\lambda(-J_s-\int_0^s b\,du)-C\lambda^2\int_0^s a\,du\}\le1.
$$
In this second inequality all path functionals are expressed in the reversed coordinates. The orientation of $J$ changes, while the time integrals of the state functions do not.

The entropy inequality $E_P F\le D(P\|Q)+\log E_Q e^F$, applied to the maximum of the two signs of the second exponent, gives for $0<\lambda\le1$
$$
 E_P\left|J_s+\int_0^s b\,du\right|
         \le \frac{D(P\|Q)+\log 2}{\lambda}
                         +C\lambda E_P\int_0^s a\,du .
$$
For $J_s-\int_0^s b\,du$ the same holds with zero entropy cost using the first inequality. Subtracting, multiplying by $q$, taking $q\downarrow0$ for fixed $\lambda$ and then $\lambda\downarrow0$ proves
$$
             \sup_{s\le T} q E_P\left|\int_0^s Y_1(q-Y_2)\,du\right|
                                         \longrightarrow0.          \tag{B7}
$$
This estimate compares path laws at a deterministic horizon; it does not assume a reversible environment viewed from a moving front.

## 4. Marginal drift and bracket convergence

For either side,
$$
            q^2\int_0^{t/q^3} Y_1\,ds\ \longrightarrow t,\qquad
            q\int_0^{t/q^3}Y_1Y_2\,ds\ \longrightarrow t             \tag{B8}
$$
uniformly in probability for $0\le t\le t_*$. For the first limit integrate (B3) for $Y_1$: the endpoint term is bounded before scaling, the $Y_1Y_2$ integral has mean at most $C/q$, and the martingale has mean-square maximum $O(T)$ by bounded jump intensities. Multiplying by $q^2$ makes all these errors negligible. The second limit at deterministic times follows by (B7); upgrade to uniform convergence by monotonicity of the integrated process and a finite grid.

Consequently (B3) yields limiting drifts $-t/2,+t/2$ for the rescaled corrected left and right positions. Their rescaled martingales have jumps bounded by $Cq$ and brackets converging uniformly in probability to $t$ by (B4) and (B8).

## 5. Common motion at contact

Write $D=R-L$ for the span, $I_i=\mathbf1_{\{D=i\}}$, and $I_{101},I_{111}$ for the indicators of span two with the middle site respectively healthy or infected. The instantaneous cross bracket for the martingale parts of $Z_L,Z_R$ is
$$
           a_{\times}=p(1-p/2)(q I_0+p I_1)
                        -\tfrac{p^2}4(q I_{101}+p I_{111}).          \tag{B9}
$$
For a singleton, either exterior birth moves both corrected positions in the same direction with magnitudes $1-p/2$ and $p/2$. For a dimer, the two possible deaths have these same products and exterior births move only one corrected position. At span two only a middle flip affects both and the signs are opposite. At larger spans no single flip affects both. In particular at span two the rate is the ordinary single refresh rate even with two infected neighbors.

The last terms of (B9) are negligible after integration and multiplication by $q^2$. Indeed $I_{111}\le Y_1^RY_2^R$, and
$$
          \mathcal A I_{111}\ge q I_{101}-(3p+2q)I_{111}
$$
by counting entrances through middle infection and all exits. Thus $q E\int_0^T I_{101}\,ds=O(1/q)$ too. Also $\mathcal A I_0=2p I_1-2q I_0$. The associated martingale has mean-square maximum $O(T)$. Hence uniformly for $s\le T$,
$$
                   q^2\int_0^s(p I_1-q I_0)\,du=o_P(1).
$$
Putting these together, since $2p(1-p/2)\to1$,
$$
       q^2\int_0^{t/q^3} a_{\times}\,ds
                   =C_q(t)+o_P(1),\qquad
       C_q(t)=\int_0^t\mathbf1_{\{D_{u/q^3}=0\}}\,du                \tag{B10}
$$
uniformly on the given interval. Both the singleton and the dimer terms are essential.

## 6. Identification of the limit

The martingales are tight with continuous limits by §4 and the martingale functional CLT in each coordinate. The $C_q$ are nondecreasing and 1-Lipschitz. In any joint subsequential limit the martingale parts are continuous local martingales in the joint filtration, with individual brackets $t$ and cross bracket $C=\lim C_q$. This standard martingale limit step can also be seen by stopping when the sum of individual rescaled brackets reaches $2t_*+1$, an event of vanishing probability by §4. These brackets are continuous; after stopping, bounded brackets and uniformly bounded jumps give bounded fourth moments of the martingales by the martingale moment inequality. Thus martingale and compensated-product identities pass against bounded continuous functions of the past, including $C_q$ and the rescaled positions. This identifies the stated brackets and common filtration.

The rescaled position corrections vanish uniformly. Thus the limiting positions have the claimed drifts, stay ordered, and $dC$ is supported on $\{\mathcal L=\mathcal R\}$ by (B10)'s definition of $C_q$ (on any compact interval of strict separation the approximating occupation is eventually constant under a uniform a.s. representation). For $D^*=\mathcal R-\mathcal L$ the bracket is $2(t-C(t))$. By the occupation density formula for continuous semimartingales,
$$
              \int_0^{t_*}\mathbf1_{\{D^*=0\}}\,d\langle D^*\rangle=0 .
$$
Since $0\le dC\le dt$ this forces (B2), not merely an inequality on the amount of common motion.

For clarity the bracket description gives the usual weak SDE: restrict the two martingales to the set of strict separation and take one common martingale on the coincidence set, where their difference has zero quadratic variation. Complete each of these three restricted noises on its missing times with independent auxiliary Brownian noise. The resulting triple has identity bracket matrix and so is a triple of independent Brownian motions by Lévy's characterization. Under the scaling $(\mathcal L_{4t}/2,\mathcal R_{4t}/2)$ the drifts become $-1,+1$, so weak uniqueness is precisely [Sun–Swart, Proposition 2.1](https://arxiv.org/pdf/math/0610625#page=19). Every subsequence has the same limit, proving (B1).
