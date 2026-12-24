# A marked excursion law for the branching-coalescing point set

Research companion. [Swart's Banff lectures, §5.2, p. 91](https://www.ceremade.dauphine.fr/~toninelli/Banff_lecture_notes_Jan.pdf#page=91) ask for an excursion measure away from singleton sets. This is the **point-set process** from a singleton, not the classification of all cuts of the stationary backbone in [PROOF.md](PROOF.md). The two results are independent.

## 1. Description

Let $X$ be the standard Brownian-net branching-coalescing point set from $\{0\}$, with extreme drifts $\pm1$. Write
$$
 L_t=\min X_t,\quad R_t=\max X_t,\quad
             D_t=R_t-L_t,\quad C_t=(L_t+R_t)/2,\quad
 A_t=\int_0^t\mathbf1_{\{D_s=0\}}\,ds.
$$
Thus our local-time convention is simply physical time spent as a singleton. For each open excursion interval $(g,d)$ of $D$ away from zero, put
$$
     \ell=A_g,\qquad \zeta=d-g,\qquad
     e_u=X_{g+u}-C_g,\quad 0\le u\le\zeta,
$$
where the final value is included only for finite $\zeta$. A mark is this full translated set-valued path with its lifetime. View finite paths as held constant after their endpoint. Use ordinary Hausdorff distance on nonempty compact sets of the line. On bounded time intervals the paths of $X$ are continuous in this metric, by the compactified continuity and finite continuous extremes.

**Theorem.** The marked sequence $(\ell,e)$ is a Poisson random measure of intensity $d\ell\,\mathbf n(de)$, stopped **including** its first infinite excursion. The following formulas describe $\mathbf n$:
$$
\begin{aligned}
 \mathbf n(\sup\operatorname{diam} e\ge h)&=\frac4{1-e^{-2h}} \qquad(h>0),\\
 \mathbf n(\zeta=\infty)&=4,\qquad
 \mathbf n(\zeta\in dt,\ \zeta<\infty)=\frac{e^{-t}}{\sqrt\pi\,t^{3/2}}\,dt .
\end{aligned}                                                        \tag{1}
$$
Write $\Lambda(c,y)$ for the law of the endpoints $c\pm y/2$ together with an independent Poisson point process of intensity 2 on their open intervening interval, including the singleton convention at $y=0$. Write $\varphi_v$ for the density of a centered normal of variance $v$. At positive age $t$ the entrance law is
$$
 \boxed{\displaystyle
 \mathbf n(e_t\in dK,\ t<\zeta)=
 \int_{\mathbb R}\int_0^\infty
    \varphi_{t/2}(c)\,
    \frac{2y}{t\sqrt{4\pi t}}\exp\!\left[-\frac{(y-2t)^2}{4t}\right]
                  \Lambda(c,y;dK)\,dy\,dc.}                           \tag{2}
$$
Given the set at that age the future is the branching-coalescing point set from that set up to its first singleton, including this terminal value. Thus (2) and the usual killed transitions specify full path marks, not just the width excursion. In addition to the marks the only randomness required to recover $X$ is an independent standard Brownian motion in the clock $\ell$, accounting for motion on the singleton set.

The underlying Feller process and the sticky left-right pair are due to [Sun–Swart, *The Brownian net*](https://arxiv.org/pdf/math/0610625), denoted SS. Scalar Brownian excursion theory and the splitting of the pair's noises are prior; compare also [Schertzer–Sun–Swart, *Special points of the Brownian net*, §4](https://arxiv.org/pdf/0806.2326#page=40) for excursions of a different pair involving a dual path. The key extra feature here is the interior law in (2) and the entire point-set mark, rather than the scalar excursion constants. Product measures between moving shock fronts are classical for related discrete models; see e.g. [Jafarpour–Masharian, (7)–(8)](https://arxiv.org/pdf/0802.2699#page=2) and references there. We give the specific conditional identity needed below from the reversible arrows of SS.

## 2. The conditional interior law

From any nonempty compact start with given extremes, the two extremes evolve autonomously as a left-right pair (SS §§1.4, 2.1 and containment). More precisely the pair is Markov also in the filtration of $X$, by SS Theorem 1.11 and the extremal-path description. Write $P$ for the semigroup of $X$ and $Q$ for the semigroup of the projected process $(C,D)$. Then
$$
                         \Lambda P_t=Q_t\Lambda .                    \tag{3}
$$

To prove this, use the parity-lattice arrows of SS with branching probability $\beta$, otherwise a single uniformly chosen direction. From a finite nonempty set the weight of each configuration $F$ for detailed balance across one time step is $\rho^{|F|}$, with $\rho=4\beta/(1-\beta)^2$. Indeed after multiplying by this weight, the weight of any particular arrow collection on $F$ is $(2\beta/(1-\beta))^{\#\mathrm{arrows}}$. Transpose all arrows, interchanging its starting and ending sets, to see balance. The two extremes alone are Markov since the lattice arrows cannot cross without coalescing. Conditional on its extremes under the balance weight, the set has independent interior occupations of probability $\rho/(1+\rho)$. Given the new extremes the conditional ending law is again this law, for any prescribed old extremes with that conditional starting law: after transposition the probability of reaching those old extremes depends only on the new extremes. This proves the discrete version of (3); only finite sums for each fixed pair of extreme states are needed.

Take space unit $\epsilon$, time unit $\epsilon^2$, $\beta=\epsilon$. The interior occupations, spaced by $2\epsilon$, converge to the Poisson law in $\Lambda$ whenever the two scaled endpoints converge to finite endpoints, also in the coalesced case. The whole set at a fixed scaled time with rounding to the grid converges by [SS Proposition 8.4](https://arxiv.org/pdf/math/0610625#page=52), conditioning on independent initial sets and using a representation with almost sure initial convergence. Evaluation of compact families of paths from a common time is continuous at finite horizons here, with a.s. bounded limiting extremes. Taking also the endpoint projections on both sides proves (3).

In particular if started according to $\Lambda$ at given extremes, then at deterministic $t$ the conditional law of $X_t$ given the **entire history** of $(C,D)$ through $t$ is $\Lambda(C_t,D_t)$. Indeed apply (3) successively at finitely many times, noting that the projection is fixed under each link $\Lambda$, and pass to the history by continuity. This holds also at finite stopping times for the endpoint filtration, by rounding up on dyadic grids, first testing against bounded continuous functions and using weak continuity of $\Lambda$. This is an assertion about the set at one time, not conditional independence between interiors at different times.

## 3. Marked regeneration

From SS §§2.1–2.2, $D$ has drift 2 and bracket rate $2\mathbf1_{\{D>0\}}$. The center is a continuous martingale with bracket rate $1/2$ when apart and 1 when together; conditionally on the entire gap trajectory it is a Brownian motion with this time change. For the last fact use SS Lemma 2.2: the difference of the moving drivers determines the clocks, independently of their half-sum and of the common driver. These martingale statements hold also in the filtration of $X$ by autonomy. The gap tends to infinity almost surely by its drift and the martingale strong law.

Fix $h>0$, let $T_h$ be the first hit of width $h$, and call the excursion attaining this first hit the first retained mark. The hit is finite, with $\mathbb E T_h\le h/2$ by stopping the drift martingale. With $s(y)=1-e^{-2y}$, Itô's formula gives
$$
                 s(D_t)-4 A_t\quad\text{a martingale}.
$$
Indeed the drift vanishes for positive gap and $2s'(0)=4$. Thus $\mathbb E A_{T_h}=s(h)/4$. At any deterministic clock level $b>0$, if reached before $T_h$, the first time reaching it is a singleton stopping time. The strong Markov property of $X$ (SS Theorem 1.11) and translation invariance restart the process from the singleton, translated to zero. This shows that $A_{T_h}$ is exponential of rate $\lambda_h=4/s(h)$ and independent of the first retained mark. In detail the probability of reaching $b$ before $T_h$ is $\mathbb P(A_{T_h}\ge b)$, multiplicative in positive $b$ by restart; the finite strictly positive mean therefore fixes the exponential law with no atom at zero. On reaching $b$ the first retained mark still has its original law, since the path is then a singleton and no mark reaching $h$ has yet occurred.

Write $\nu_h$ for this mark law. At the hit, the gap until return moves as a Brownian motion of variance rate 2 with drift 2, so $\nu_h(\zeta=\infty)=s(h)$. If there is a return, it is a stopping time and we repeat from the translated singleton. This proves the stopped Poisson description for threshold $h$, with intensity $\lambda_h\nu_h$. These measures agree by restriction: for $0<h'<h$, thinning the lower-threshold process to excursions reaching $h$ retains the terminal infinite excursion almost surely and gives precisely the higher-threshold process. The first waiting time and mark identify its intensity. Thus they define the claimed measure $\mathbf n$ by increasing union, and the stopped law of all excursion marks follows by thresholds decreasing to zero. This proves the first two identities of (1).

## 4. Entrance and lifetime formulas

On a retained excursion let $H_h$ denote the age at first hit of width $h$. Under $\nu_h$, subtract the center at that hit and observe the set-valued excursion from there until first singleton. By §2 applied to the original process at $T_h$, and the strong Markov property there, this is the process started with law $\Lambda(0,h)$ and stopped at first singleton. Before stopping, the projected width transition density is
$$
 p_t^+(h,y)=\frac{ e^{y-h-t}}{\sqrt{4\pi t}}
       \left[\exp\!\left(-\frac{(y-h)^2}{4t}\right)
                 -\exp\!\left(-\frac{(y+h)^2}{4t}\right)\right],
                     \qquad y>0 .
$$
The center displacement is independent with density $\varphi_{t/2}$ on survival. At that time the interior link is still $\Lambda$ conditional on the endpoint history, so in particular on survival. As $h\downarrow0$, $\lambda_h p_t^+(h,y)$ converges in $L^1(dy)$ to the $y$-factor in (2), by differentiation and Gaussian domination for $h\le1$.

For the passage from hits to actual ages, on every nontrivial mark $H_h\to0$ and the center at $H_h$ tends to zero as $h\downarrow0$. The indicators of reaching $h$ and surviving more than $t$ additional time increase to $\mathbf1_{\{\zeta>t\}}$. Their integrals are $\lambda_h\int p_t^+(h,y)\,dy$, bounded for each fixed $t>0$. We can therefore use dominated convergence on $\{\zeta>t\}$ for the recentered set at $H_h+t$, testing by bounded continuous functions, proving (2). The same argument applies to the recentered **entire future** from $H_h+t$, held constant on hitting a singleton: the laws at that age on survival converge even in total variation by the $L^1$ estimate and the common link. Applying the same stopped Markov kernel cannot increase total variation, and pathwise convergence on the mark side follows from continuity. This gives the claimed subsequent laws and determines the measure by its restrictions to $\{\zeta>t\}$ as $t\downarrow0$ (use the future formulas from earlier and earlier positive ages for any finite list of observation times).

Integrating (2) gives the lifetime tail
$$
           \mathbf n(\zeta>t)
                =\frac{2e^{-t}}{\sqrt{\pi t}}+4\Phi(\sqrt{2t}),
$$
with $\Phi$ the standard normal CDF. Differentiation gives the remaining identity of (1).

## 5. Singleton motion and reconstruction

Let
$$
                  M_t=\int_0^t\mathbf1_{\{D_u=0\}}\,dC_u,
                    \qquad \langle M\rangle_t=A_t .
$$
It is continuous and constant on excursions, and so is a continuous motion in the clock $A$ up to its final value. Its independence in that clock from the **full** marks, not merely the widths, is checked next.

First retain only the marks reaching $h$ as in §3. Up to the first such mark, put $V=A_{T_h}$ and $M^*_b=M_{\sigma_b}$ on $b\le V$, with $\sigma_b$ the first time $A$ reaches $b$ and $\sigma_0=0$. In particular $M^*_V=M_{T_h}$. For real $\theta$ set
$$
           F(b)=\mathbb E[e^{i\theta M^*_b};\,V>b].
$$
This is multiplicative by the restarts. Stop the exponential martingale for $M$ at $\sigma_b\wedge T_h$; its modulus is bounded by $e^{\theta^2 b/2}$. On the event $V\le b$ the expectation of the stopped exponential differs from the probability of that event by $o(b)$ as $b\downarrow0$, also if the event is restricted by any bounded mark test of modulus at most one (then compare with the expectation of that test). Indeed the stopped fourth moment of $M$ is $O(b^2)$ by the martingale moment inequality and $\mathbb P(V\le b)=O(b)$, giving error $O_\theta(b^{5/4}+b^2)$ by Hölder. Hence
$$
         F(b)=\exp[-(\lambda_h+\theta^2/2)b].
$$
Likewise if $J$ denotes the first retained mark, for any bounded measurable $f$,
$$
 \mathbb E[e^{i\theta M^*_V} f(J);\, b<V\le b+\Delta]
           = F(b)\big(\lambda_h\Delta\,\nu_h(f)+o(\Delta)\big).
$$
Here use the restart at $\sigma_b$, the same small-interval bound and the independence in §3. Thus, given the waiting time and mark, the terminal increment has the normal law of elapsed clock length. Inserting finitely many earlier deterministic clock times and using the first identity separately with each increment's Fourier parameter shows that the whole stopped motion is a standard Brownian segment conditional on that waiting time and mark. The identities determine these laws by summing over intervals, or by differentiation in the waiting time.

Repeat after each return. For each threshold the joint law is that of the stopped marked process and a separate standard Brownian motion run until the terminal mark's label. Letting the threshold decrease gives the assertion for all marks, since the terminal label stays the same.

Finally physical time is recovered by inserting intervals of lengths $\zeta$ at their respective labels into the singleton clock, ending with an infinite interval. The sum of finite lengths is locally finite in the clock by (1). At a singleton time its position is the independent Brownian motion at the current label plus the sum of all completed excursion displacements, each the sole point of $e_\zeta$. Sum by a decreasing height cutoff, not by an assertion of absolute convergence. To verify the rule on the original process, condition on $D$: center increments on the excursion intervals are independent centered Gaussian increments of variance rate $1/2$, and the integral on the complement is $M$. This conditional description of the integral follows also by approximating its integrand by continuous functions of $D$ in the stochastic-integral norm. On any bounded physical horizon the total time in omitted excursions tends to zero pathwise; conditional maximal $L^2$ bounds on the omitted increments therefore give uniform convergence in probability at singleton times (and convergence along a subsequence suffices for reconstruction). During each excursion translate its mark by the recovered starting position. This recovers the continuous set-valued process and completes the description.
