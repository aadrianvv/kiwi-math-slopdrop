# Positive front variance and Gaussian cutoff profiles at all infection densities

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r438.md). This is not peer review or formal verification.

Companion to [PROOF.md](DRIFT-ESTIMATES.md), using its §§2–3. In this note $v$ denotes the actual limiting front speed, not the smaller cone constant in (1) there.

## 1. Statements

Use the one-dimensional FA-1f model of [PROOF.md](DRIFT-ESTIMATES.md) with $q\in(0,1)$ fixed, infections denoted by one. Write $p=1-q$ and let $\Phi$ be the standard normal distribution function.

**Front theorem.** For the rightmost infection starting with any nonempty configuration bounded to the right on the line, there are $v,\sigma>0$ depending only on $q$ such that
$$
                 \frac{X(t)-X(0)-vt}{\sqrt t}
                          \ \Longrightarrow\ \mathcal N(0,\sigma^2) .
                                                                    \tag{P1}
$$
This holds uniformly over starts and also on the positive half-line with a fixed exterior site at 0, either infected or healthy. A fixed infection counts as a possible rightmost infection; without one the initial configuration must contain an infection. All these cases have the same constants. Moreover the speed law $X(t)/t\to v$ holds almost surely for each fixed start.

**Profile theorem.** Take the interval $1,\ldots,L$, choosing each of its two exterior sites to be pinned infected or pinned healthy, or take the cycle of length $L$. If there is no infected pin, restrict to configurations with at least one infection. The equilibrium is product Bernoulli$(q)$ on the $L$ sites, conditioned on nonemptiness in the latter case. For a deterministic initial configuration, let $g$ range over its maximal nonempty runs of healthy sites among the $L$ sites, including runs abutting the boundary; let $\ell_g$ be the length and $j_g$ the number of ends abutting infections, counting pins. Thus $j_g=1$ or $2$, and a cycle with just one infection has one run with $j_g=2$. Write $d_\eta(t)$ for TV distance to equilibrium. Then, for every fixed $0<c_0<C_0<\infty$, uniformly over these initial states and $c_0 L\le t\le C_0 L$,
$$
             d_\eta(t)
             =1-\prod_g\Phi\left(\frac{j_g vt-\ell_g}{\sigma\sqrt{j_g t}}\right)
                     +o(1).                                        \tag{P2}
$$
An empty product equals one. In particular set $J=2$ on the cycle or when **both** exterior sites are pinned infected, and $J=1$ otherwise. The worst-start profile is
$$
 \lim_{L\to\infty}\sup_\eta d_\eta\left(\frac L{Jv}+x\sqrt L\right)
                        =\Phi\left(-\frac{Jv^{3/2}}{\sigma}x\right)
                      \qquad(x\in\mathbb R).                       \tag{P3}
$$

At high $q$, front convergence and a CLT on the line were obtained by [Blondel–Deshayes–Toninelli](https://arxiv.org/abs/1803.08761), and a uniform half-line CLT with the exterior infection, starting-state bounds and a cutoff window of order at most $\sqrt L$ for the interval with both exterior infections by [Ertul, Theorems 2.1, 2.2 and 5.1](https://arxiv.org/pdf/2103.00019). In particular we are not claiming the high-density cutoff location or the idea of tracking initial runs as new. We adapt their two-stage front coupling; the new drift from [PROOF.md, §2](DRIFT-ESTIMATES.md) replaces the high-density contact-process input. A rapidly local corrector gives positivity of the variance and the joint fluctuation analysis, without assuming the initial run ends evolve independently. The profile claim here concerns **linear** observation times, not arbitrary sublinear starting-state scales.

## 2. Marked fronts and distance to an infection

Adjoin both half-line models to the moving-frame state space of [PROOF.md, §2](DRIFT-ESTIMATES.md). The tail, read starting with the front at index zero, may end in a special symbol at distance $k$ representing the pinned site: either infected ($k\ge0$) or healthy ($k\ge1$). All subsequent symbols are blanks. The unmarked tails with no such end are the original line model. This is a compact space with the prefix topology. On finite marked tails run the stated half-line dynamics, so that $k$ is the front position relative to the fixed site, and in particular a pinned front cannot retreat. A push when the front is pinned leaves the pinned symbol one step behind. All tail jumps of the front have combined rate at most one as before. The process is Feller by finite propagation and Poisson domination of front jumps, including continuity as the mark recedes to infinity.

No invariant probability can charge either class with a finite mark. For a fixed type these states are just finite subsets of the positive integers (nonempty for a healthy pin), recording the mobile infections. The chain is irreducible by filling a sufficiently large finite interval from any infection, then reversing paths. It is nonexplosive since over bounded times the front position stays bounded almost surely. The reversible weights
$$
                     w(A)=(q/p)^{|A|}
$$
have infinite sum. For clarity, path reversal gives detailed balance also for the time-one kernel $K$, by summing over finite paths. An invariant probability $\nu$ would make $h=\nu/w$ an integrable $K$-harmonic function. Jensen for $u/(1+u)$, integrated against $w$, must be equality since both sides are integrable and $w$ is invariant. Strict concavity forces $h$ constant because $K$ is irreducible with positive self-transitions, an impossibility. Restriction of a tail invariant probability to either finite-mark class would itself be invariant since the classes and their complement are preserved.

Consequently the minimum stationary drift in [PROOF.md, §2](DRIFT-ESTIMATES.md) is unchanged. The occupation-measure argument there applies verbatim, the instantaneous drift being a continuous function also of the nearby mark. We get (2) there uniformly over all three types for a common fixed $T$. Since displacements over $T$ have uniform exponential moments, for suitable $a>0$, $\rho<1$,
$$
                    \sup_y E_y e^{-a(X(T)-X(0))}\le\rho .
$$
Thus for some $v_0>0$ and every $s\ge1$,
$$
       \sup_y\mathbb P_y(X(s)-X(0)<v_0s)\le C e^{-cs}.              \tag{P4}
$$

We will also use the following quantitative form of (7) in [PROOF.md](DRIFT-ESTIMATES.md), valid on the line, half-line and in all finite models above:
$$
        E e^{aD_z(s)}\le C(1+e^{a D_z(0)-cs}),                       \tag{P5}
$$
decreasing $a,c>0$ as needed. Here $D_z$ measures distance to any infection, including pinned infections. To check the boundary cases, for $D_z(0)\ge20M$ with a large fixed $M$ choose a shortest direction toward a closest infection. Its advance toward $z$ for duration $T$ can be compared with the front having this start and the same configuration behind, retaining any pin behind (or the pin at the front itself). Put all healthy sites ahead. On a cycle copy just the local configuration behind and use an unmarked tail. Until a displacement or outside influence crosses a buffer of $M$ sites, the comparison is exact, as the segment toward $z$ starts empty of infections. The relevant radius-$4M$ neighborhood contains neither a boundary ahead nor any wraparound ambiguity; a pin behind is respected. The exception has probability at most $CM T^M/M!$ by ordered rings. The positive increment of $D_z$ is dominated by the transfers along a followed infection as in §3 there, with no transfers when pinned. Bounded second moments and (2) give a strictly negative upper bound on the expected distance increment over $T$ at large distance. More explicitly one may upper bound the increment by minus the comparison advance on the good event and by the transfer count on failure; these upper bounds have uniform exponential moments. Taylor expansion gives a strict multiplicative drift for the exponential, with bounded cost for smaller distance. Iteration with the transfer bound on the final partial step proves (P5).

## 3. Rapid mixing from dense configurations

Here we need quantitative time dependence on finite intervals, not a log-Sobolev constant uniform in size. Suppose initially $D_z(0)\le H$ for every site in a finite model of size $N$. For $m$ sufficiently large, $12(H+1)\le m\le N$, we claim that
$$
 \|\mathcal L(\eta(s))-\pi_N\|_{\rm TV}
     \le C\sqrt{N}\left(e^{-s/(Cm^7)}+e^{-cm}\right),                \tag{P6}
$$
where on this line $\pi_N$ means the *unconditioned* product law even in the no-infected-pin case. Conditioning it on nonemptiness changes TV by at most $p^N$.

We give the polynomial estimate in detail. On an interval of $l$ sites with internal constraints only, conditioned nonempty, the Poincaré constant is at most $Cl^6$. Extend a test function to the empty state by its value on the singleton at the left end. Its product variance dominates the nonempty variance times $1-p^l$. Use ordinary product variance tensorization, comparing each unconstrained single-site addition to an internal legal path. From a nonempty state $A$ to $A\cup\{i\}$, take a nearest infection $j$ to $i$; move this infection through the empty corridor to the neighbor of $i$ by successive steps of first adding then removing. Add at $i$ and move the transported infection back to $j$ by the reverse steps. Each step is legal. For an addition from the empty state use instead transport from the left singleton to $i$. All paths have length at most $Cl$, and every visited pattern differs from the original by at most three sites. The product weight of the original is thus bounded by a fixed multiple of each visited weight. For a given legal edge at most $Cl^3$ original patterns and $l$ choices of addition site are possible, each with at most $Cl$ traversals; Cauchy–Schwarz charges one further factor $Cl$. This proves the bound since legal flip rates are bounded below by $\min(p,q)$ and conditioning costs the same normalizing factor on both sides.

On that nonempty class the relative entropy of any law is at most $Cl^7$ times its entropy dissipation. In fact, for a density $f^2$ with $f\ge0$, $\pi(f^2)=1$ in the conditioned law, the minimum atom is at least $\min(q,p)^l$, so
$$
 f^2\log(f^2)-f^2+1\le Cl(f-1)^2,\qquad
                  \pi[(f-1)^2]\le2\operatorname{Var}_\pi f .
$$
The scalar inequality follows by bounding the ratio continuously near one and using the logarithm of the density bound for $f\ge2$. Apply the Poincaré inequality and $(u-v)(\log u-\log v)\ge4(\sqrt u-\sqrt v)^2$ on edges.

Partition the $N$ sites into intervals with lengths in $[m,2m]$, cutting a cycle arbitrarily. As in [PROOF.md, §5](DRIFT-ESTIMATES.md), tensorization and conditioning each interval on emptiness bound the full product relative entropy $\mathcal H$ at time $s>0$ by
$$
             \mathcal H(s)\le C m^7(-\mathcal H'(s))+CN e^{-cm}.
$$
Indeed each block is empty with probability at most $Ce^{-cm}$ by (P5) at its central site, uniformly in time. Its emptiness contribution to entropy is at most $2m|\log p|$ times this probability plus $-\log(1-p^m)$. Internal dissipation is dominated by actual dissipation. The entropy identity remains valid in a closed nonempty class using product reference measure, because no legal edges leave the class. Integrating from $\mathcal H(0)\le CN$ and using Pinsker proves (P6).

## 4. Coupling the moving frames

Let $Y$ be the augmented front state. We show there exists $b>0$ such that for every $A>0$,
$$
 \sup_{y,y'}\|\mathcal L_y(Y(t)_{0:\lfloor bt\rfloor})-
                   \mathcal L_{y'}(Y(t)_{0:\lfloor bt\rfloor})\|_{\rm TV}
                  \le C_A (1+t)^{-A}.                            \tag{P7}
$$
We detail the scales and boundary conditions in a version of the two-stage coupling of [Blondel–Deshayes–Toninelli, §§5–6](https://arxiv.org/pdf/1803.08761#page=16).

Call a probability error rapid if it is $O_A(t^{-A})$ for every $A>0$. Work at large $t$, let $D=\lfloor v_0t/30\rfloor$ with $v_0\le1$ in (P4), and set, rounding up,
$$
 h_1=(\log t)^2,\quad s=(\log t)^{20},\qquad
 h_2=(\log\log t)^2,\quad r=(\log\log t)^{20}.
$$
At any deterministic time $u\in[t/2,t]$, except with rapid probability uniformly in the start, the first $4D$ sites behind the front contain no mark, and all these sites have distance at most $h_1$ to an infection. Indeed except with exponentially small probability the front has advanced at least $5D$ by (P4) and at most $Ct$ by Poisson domination. Each possible site $z$ in that range behind the front has then been visited by it. For the first visit $\tau_z$, (P5) from that stopping time gives
$$
             E[\mathbf1_{\{\tau_z\le u\}} e^{aD_z(u)}]\le C .
$$
This follows by conditioning on $\tau_z$ and the configuration there; one need not condition on the final front location. Sum the tail estimates over $O(t)$ sites. Call such starting frames good.

Make trials of duration $s+r$ in the last $\epsilon t$ units of time for small fixed $\epsilon>0$. At the start of a trial recenter each process at its own front. From any two good frames we can produce agreement through depth $D/2$ at the end of the trial with probability at least $\tfrac12 e^{-2r}$. Here and below endpoints are rounded inward if necessary.

First, after duration $s$, the depth interval $[6Bs,D]$ in the frame of each current front is within rapid TV error of product law, for a sufficiently large fixed $B$. To verify this from a deterministic good state with front initially at 0, use a finite copy on $[-3D,-3Bs]$ with both exterior infections pinned and the original clocks there. It starts with all distances at most $h_1$, since cutting off any outside infection and pinning can only improve distances. By (P6) with $m=\lceil 12(h_1+1)\rceil$ its law has rapid error from product. The current front position can, with error $Ce^{-cs}$, be computed using only clocks on $[-2Bs,2Bs]$: for example truncate the tail at $-2Bs$ with a pinned infection, freeze the distant right exterior healthy, and use finite propagation and the Poisson bound on leaving $[-Bs,Bs]$. This approximation is independent of the finite copy. For any approximating front position in $[-Bs,Bs]$, the queried sites all lie in $[-D-Bs,-5Bs]$, where the copy agrees simultaneously with the true evolution except with error $Ce^{-cs}$ by ordered rings. Under the independent product comparison the queried law is product regardless of the chosen shift (clip the shift to the stated range). This proves the assertion, without conditioning the clocks on absence of propagation.

Second, at that same time, all sites in the first $7Bs$ positions behind the current front are within distance $h_2$ of an infection with probability $1-o(1)$ from any good frame. Indeed all possible sites among $[-8Bs,0]$ started within distance $h_1$, so (P5) gives a uniform exponential moment after time $s$. Use the first-visit estimate for sites to the right, the front displacement bound and a union bound over $O(s)$ sites. Also no mark has reached these depths or depth $D$, except with rapid error.

Couple the two $[6Bs,D]$ words maximally after time $s$, filling out the states with their proper conditional laws. The preceding successes hold simultaneously with probability $1-o(1)$. Recenter, find a common infection at depth $k$ in $[6Bs,6Bs+3h_2+2]$ (use the distance bound at depth $6Bs+h_2+1$), and for the next $r$ units couple the events of no rings at that site and the current front. This joint freezing costs $e^{-2r}$; on failure use the correct complementary conditional dynamics. On success:
* Between these two fixed infections, each copy starts with all distances at most $h_2$, and the interval has length $k-1$. Couple its two terminal states maximally. They agree with probability $1-o(1)$ by (P6) with $m=\lceil12(h_2+1)\rceil$.
* Ahead of the front use identical dynamics; with this pin in place the two advances and their new configurations agree. Beyond the deeper pinned infection use identical clocks in the common region. By finite propagation they agree through depth $D/2$ relative to the old front except with probability $Ce^{-cD}$.

Conditional on the freezing these three systems in each copy are independent. The common front has moved only forward in net distance from the frozen site. This proves the stated one-trial bound. In every other case not specified use any coupling with correct marginal transitions.

After a first success use the same graphical construction with fronts aligned for the remaining time, at most $\epsilon t$. Taking $\epsilon$ small enough, except with probability $Ce^{-ct}$ neither front leaves a radius $D/12$ neighborhood and no disagreement can cross from depth $D/2$ to depth $D/3$. Hence the final frames agree to depth $D/5$. At deterministic trial starts the unconditional probability of bad frames is rapid, even under the coupling, since the separate marginals are unchanged. The probability of finding no success with all trial starts good is at most
$$
           (1-\tfrac12 e^{-2r})^{\lfloor\epsilon t/(s+r)\rfloor},
$$
by successive conditioning. This too is rapid. The union bound proves (P7).

## 5. Correctors for drift and variance

By (P7) there is just one stationary tail law $\mu$ (compactness gives existence). Say a bounded real function is rapidly local if changing coordinates beyond depth $m$ changes it by at most $C_A(1+m)^{-A}$ for each $A>0$. Let $P$ be the time-one front-frame kernel. If $F$ is rapidly local then
$$
               H_F=\sum_{n\ge0}(P^n F-\mu F)                       \tag{P8}
$$
converges uniformly to a bounded rapidly local function. In fact the summands have rapid uniform decay by (P7), approximating $F$ by functions of the indicated prefixes. For two tails agreeing through depth $m$, couple by the same clocks. Up to time $\kappa m$ for sufficiently small fixed $\kappa>0$, the fronts and their first $m/3$ positions agree except with probability $Ce^{-cm}$ by finite propagation and the front jump bound. This estimates the first $\kappa m$ terms of the difference; use the rapid decay for the rest.

Write $U=X(1)-X(0)$, $f(y)=E_y U$, $v=\mu f>0$ (by the stationary drift in §2), and $h=H_f$. The function $f$ is rapidly local by the same coupling over one step and bounded jump moments. The corrected displacement
$$
            M=U-v+h(Y(1))-h(y)
$$
has mean zero for every start since $h-Ph=f-v$. It has a uniform exponential moment in absolute value. Put
$$
                 g(y)=E_y M^2,\qquad \sigma^2=\mu g,\qquad k=H_g .
$$
Here $g$ is rapidly local by the one-step coupling, rapid locality of $h$ and uniform fourth moments. In particular $k$ exists and is rapidly local. We have $\sigma^2>0$: with uniformly positive probability there are at least $K$ advances and no retreat attempts in one unit, by the independent rate-$q$ advance clock and rate-$p$ potential retreat clock. Choose fixed $K>2\|h\|_\infty+v+1$.

Successive $M$ are martingale differences. Their conditional variances have averages converging in probability to $\sigma^2$ uniformly in the initial state: use $g-\sigma^2=k-Pk$, telescope, and bound the sum of the bounded martingale differences $k(Y(n+1))-Pk(Y(n))$ in mean square by $Cn$. The martingale CLT with conditional Lindeberg (automatic by the uniform exponential moments) proves (P1) at integer times, including for triangular arrays of starting states. The last partial step is negligible by Poisson domination. The speed law follows by the martingale strong law and the same domination, or exponential bounds as below.

## 6. Simultaneous fronts of long runs in finite volume

We prove (P2), including the cycle where even the two initial ends of **one** gap need not be independent. Set $H=\lceil L^{1/50}\rceil$ and sample at integer times. Constants below may depend on $c_0,C_0$. Gaps are labeled as in [PROOF.md, §3](DRIFT-ESTIMATES.md). The rule works on the cycle with at least one infection and at the boundaries of intervals: a healthy exterior gives a fixed end to an adjacent gap, which cannot become a moving end while the gap persists. A pinned infection instead counts as a moving tip when the gap reaches it, since the infection front can subsequently advance from there. In particular the number $j$ of moving tips of a given gap is constant while it lives. On a cycle a single surviving infection cannot heal, and adjacent arms of its gap are read in opposite directions.

At some integer time, initially time zero, select any gaps of length $>H$. For each run track its $j$ moving tips in their respective inward directions. Call the run active through integer time $n$ if it has survived continuously since selection and had length $>H$ at every integer observation through $n$. When active, associate to each tip the state $Y_n$ of a comparison front: read the actual configuration **behind** this tip, with a mark for the exterior site behind it in the interval case. On the cycle read the periodic configuration indefinitely behind the tip. Ahead of the comparison front use all healthy sites. In this orientation positive displacements advance into the gap. On a cycle use signed lifts along the trajectory.

For a step starting active, take $U_n$ to be the actual inward displacement over the next time unit and $Y_{n+1}$ the resulting state, also if the gap survives but is short at the end. If the label disappears during the step, define $U_n=0$, $Y_{n+1}=Y_n$ for definiteness. Once inactive at an integer time, extend each tip by a fresh ordinary comparison front from its current state, independently of the real process and the other extensions conditional on the states. This convention only extends the variables; the physical system is not modified. Denote the accumulated $U_n$ for a tip by $Z(n)$, measuring time since selection. For active gaps the length identity is
$$
                \ell(n)=\ell(0)-\sum_{\rm tips} Z(n).               \tag{P9}
$$
It holds also at a first short integer observation if the label has survived. We use a common filtration of the physical chain and all auxiliary motions up to each observation.

### 6.1. Uniform estimates and joint normality

For each tip set $W_n=U_n-v+h(Y_{n+1})-h(Y_n)$ and let $E_n$ denote conditional expectation given the history at the start of the step. For every $A>0$,
$$
 |E_n W_n|+|E_n W_n^2-g(Y_n)|+
                   |E_n k(Y_{n+1})-Pk(Y_n)|\le C_A H^{-A}.         \tag{P10}
$$
All $W_n$ have uniformly bounded conditional exponential moments in absolute value. Indeed each live tip moves at bounded rate. While active its local dynamics agree with the comparison for one unit, including the displacement and a terminal prefix of depth $\lfloor H/20\rfloor$, except with probability $Ce^{-cH}$. Use the same clocks within distance $H/4$, including any boundary behind. A displacement of either end of more than $H/20$, or information traveling across the unused margin, costs this error by bounded rates or ordered rings. The opposite end cannot be reached in the forward direction otherwise. Even if the other tip is near **behind**, its local sites are read as they actually are; no independence from that tip is being used. For the cycle this neighborhood embeds in the line. Disappearance requires the large-displacement exception. Rapid locality of $h,k$ and the moment bounds prove (P10); after stopping the estimates are exact.

For tips whose actual positions are separated by at least $H$ in graph distance at the start of an active step, the conditional covariance of their $W_n$ is bounded by $C_A H^{-A}$. Couple their respective comparisons with the two disjoint clock neighborhoods just used, filling out each with fresh independent clocks. Given the states these comparisons are independent, and each corrected variable differs from its comparison by a rapidly small amount in conditional $L^2$. If one or both tips are already in extensions, conditional covariance is zero.

Here are useful consequences. For $m+n\le (C_0+2)L$, centering the $W_i$ conditionally, telescoping $h$, and using (P10) with a large fixed $A$ gives for $u\ge0$ and $n\ge1$
$$
 \mathbb P\!\left(\left.|Z(m+n)-Z(m)-vn|>C+u\,\right|\,\mathcal F_m\right)
                     \le 2e^{-c\min(u^2/n,u)} .                    \tag{P11}
$$
In fact the predictable errors sum to at most one for large $L$, and the bounded corrector contributes at most $2\|h\|_\infty$. For the centered differences Taylor expansion and the exponential moments bound the conditional mgf by $e^{C\lambda^2}$ for small $|\lambda|$; iteration and optimization give (P11). This also applies after any integer stopping time for an allowed remaining duration.

For a bounded number of tips selected at time zero and $n\asymp L$ in this range we claim
$$
       \left(\frac{Z_i(n)-vn}{\sqrt n}\right)_i
                             \Longrightarrow \mathcal N(0,\sigma^2 I).
                                                                    \tag{P12}
$$
This holds for any sequence of starts and selected gaps, passing to fixed dimension. For the diagonal conditional variances use (P10) and the second corrector exactly as in §5: the added errors are $O_A(nH^{-A})$ before division by $n$. For the cross terms, by (P11) with probability $1-o(1)$ every selected tip has progressed at least $2H$ at every integer time between $C_*H$ and $n$, for a large enough fixed $C_*$. On that event all still-active tips are separated by at least $H$ at those times. Indeed both ends of each active two-tip gap lie inside their initial run and are separated through that run by its current length. Through the other side they have the already traversed portions of the initial run between them, even for a wrapping run with coincident initial tips. Each active tip is at least $H$ inside its initial run from either end (for a terminal one-tip run use its remaining length). Thus different runs give separated tips too. These facts follow from (P9) in directed interval coordinates, with the lift of each cycle run chosen at the start. Consequently the average cross terms vanish in probability by the covariance estimate, the first $O(H)$ terms having bounded conditional moments. The multivariate martingale CLT for the centered differences, or its scalar version applied to each fixed linear combination, proves (P12). No assumption of decorrelation at adjacent initial tips is needed.

### 6.2. Small and returning gaps

For $n\asymp L$ up to $(C_0+1)L$, except with probability $o(1)$, any gap of length at least $4H$ at $n$ has been active from time zero. To see this, for each step consider gaps entering the regime $>H$ from a previous integer observation of length at most $H$, or newly born. Except with probability $O(Le^{-cH})$ in the step, every such entry has length at most $2H$. For the at most $L+1$ previously short gaps this follows by Poisson domination of boundary moves in one unit. For new births use the same bound from their birth stopping times, summing the conditional bounds since the expected number of births in the unit is at most $L$. Birth always occurs with length one. For a gap with entry size at most $2H$, track it by (P9)–(P11) from its entry. The conditional probability it stays active through $n$ and reaches length $4H$ or more then is $Ce^{-cH}$: at least one tip would have net displacement at most $-H$, against its positive drift. Sum over the $O(L^2)$ possible entries (at most $L+1$ per integer time), using the **last** entry for a nonpersistent gap. Similarly the probability of disappearance in any step starting active among initially selected gaps is $O(L^2 e^{-cH})$ by the one-step estimate. All bounds are uniform in the initial state.

Select all initial gaps of length $>H$. Write $A_n$ for the event some selected gap is still active at $n$. With $S_g(n)$ denoting the sum of the $j_g$ extended displacements for gap $g$, a particular active gap has $S_g(n)<\ell_g-H$. If it has stopped by $n$ and did not disappear in the stopping step, it had $S_g\ge\ell_g-H$ upon stopping. By (P11) from that stopping time its probability of having $S_g(n)<\ell_g-2H$ is at most $Ce^{-cH}$, as a bound on this joint event. Thus
$$
 \mathbb P(\exists g\text{ selected}:S_g(n)<\ell_g-2H)-o(1)
     \le\mathbb P(A_n)
     \le\mathbb P(\exists g\text{ selected}:S_g(n)<\ell_g-H).       \tag{P13}
$$

For $c_0L/2\le n\le(C_0+1)L$ choose $\delta>0$ with $\delta<vc_0/4$. By (P11), selected gaps of length below $\delta L$ contribute at most $CL e^{-cL}$ to either extreme in (P13), and the same estimate holds for the omitted Gaussian tails of **all** gaps below this threshold. At most $1/\delta$ initial gaps remain. Apply (P12) to their tips, noting $H=o(\sqrt L)$. Summing over the disjoint sets of tip indices gives independent limiting Gaussian variables of variances $j_g\sigma^2$ after centering and division by $\sqrt n$. It follows that
$$
       \mathbb P(A_n)
                =1-\prod_g\Phi\left(\frac{j_g vn-\ell_g}
                                             {\sigma\sqrt{j_g n}}\right)+o(1)
                                                                    \tag{P14}
$$
uniformly. Formally on any sequence take a subsequence with fixed numbers and types of retained gaps and converging standardized thresholds in the extended reals. The finite thresholds are continuity points and the others follow by tightness. Both extremes of (P13) give the same limit.

## 7. From survival to total variation

At integer $n\asymp L$ an active gap gives a run of at least $H$ healthy sites. Its equilibrium probability of existence is at most $L p^H/(1-p^L)$. This lower bounds TV distance by $\mathbb P(A_n)-o(1)$ at such times. Conversely on $A_n^c$, up to probability $o(1)$ all gaps have length below $4H$ at $n$ by §6.2. From any such state (P6) gives TV error $o(1)$ after duration $L^{1/4}$, taking $m=\lceil 12(4H+1)\rceil$, since $m^7=O(L^{7/50})$.

At time $c_0 L\le t\le C_0 L$ use TV contraction with the lower bound at $\lceil t\rceil$, and use the Markov property with the upper bound from $\lfloor t-L^{1/4}\rfloor$. Replacing these integer arguments by $t$ in (P14) costs $o(1)$, since only boundedly many macroscopic factors matter and their arguments change by $O(L^{-1/4})$. This proves (P2).

Finally at $t=L/(Jv)+x\sqrt L$ all factors in (P2) for $j_g>J$ or $\ell_g\le L/2$ are one up to exponentially small errors. There can be at most one remaining factor, whose smallest possible value is attained up to $o(1)$ with $\ell_g=L-O(1)$. Use a completely healthy interval when there is a pinned infection and, otherwise, one infection (at the end for an interval). Substitution gives (P3).
