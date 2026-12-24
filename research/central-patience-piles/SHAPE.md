# The local deterministic shape of central patience piles

This companion uses §§1–2 of [*Central piles in patience sorting: the mean and a variance obstruction*](PROOF.md), with the same notation. Neither the variance lower bound nor any finite Bessel formula is needed.

**Theorem.** For any $0<\theta<2$ and $i=i_n\sim\theta\sqrt n$,
$$
 \frac{S_n(i)}{\sqrt n}\longrightarrow\theta\log(2/\theta)
 \quad\text{in }L^p\quad(1\le p<\infty).
$$
This proves the local $L^1$ shape assertion of [Aldous and Diaconis, 1993, Conjecture 16, p. 23](https://www.stat.berkeley.edu/~aldous/Research/OP/patience.pdf#page=23). In particular the variance is $o(n)$. This is consistent with the separate lower bound $\Omega_\theta(\sqrt n)$, which contradicts the stronger variance assertion in [their published Conjecture 11, 1999, p. 427](https://www.stat.berkeley.edu/~aldous/Papers/me86.pdf#page=15).

We explain two changes of viewpoint. A Poisson limit around a deterministic spatial point need not by itself give a limit around a particle with a prescribed index. Here coordinatewise stochastic ordering bridges that gap. And to average a tagged process over a long time, we need only convergence on **fixed** time windows and stationarity, not uniform mixing estimates.

## 1. From deterministic spatial points to a tagged index

As in the main proof, $X_j=P_j(1)$ are the pile tops on the entire positive half-line at time one, $G_j=X_j-X_{j-1}$, and $X_0=0$. Let $N(x)=\#\{j:X_j\le x\}$ (spatial count, not the Poisson sample size). This is the longest increasing subsequence length in a Poisson sample of mean $x$. For $u>0$,
$$
 N(u i^2)/i\longrightarrow 2\sqrt u\quad\text{in }L^1 .
 \tag{1}
$$
This follows by the classical law of large numbers and uniform integrability, the latter from $\Pr(N(x)\ge m)\le x^m/(m!)^2$ by counting chains. It also holds with $u$ replaced by a sequence tending to $u>0$, by sandwiching.

We use the one-line local spatial limit. In the exact form needed here, for fixed $u>0$,
$$
 \left\{(X_j-u i^2)/i:X_j\le u i^2\right\}
 \ \Longrightarrow\ \mathrm{PPP}(\rho(u))\ \text{on }(-\infty,0],
 \qquad \rho(u)=u^{-1/2}.
 \tag{2}
$$
Here a Poisson process of constant intensity $\rho$ is denoted by $\mathrm{PPP}(\rho)$. For a direct reference use [Marciniak, Maślanka and Śniady, Corollary 1.4, $k=0,w=1$](https://arxiv.org/pdf/2005.13824#page=7); compare also the earlier Poissonized spatial limit of Aldous and Diaconis (1995), Theorem 5(b), as discussed in §1.8 of that paper. Indeed truncate labels to $[0,u i^2]$, which leaves precisely the indicated positions. Conditional on $m$ input points there, divide labels by $u i^2$: these are iid uniforms in order of time. Their pile tops are the bottom row in the cited insertion-tableau convention. The cited limit gives rate one after centering labels at 1 and multiplying by $\sqrt m$. Poissonizing $m$ is harmless since $m\to\infty$ in probability and $m/(ui^2)\to1$. Multiplication by $u i/\sqrt m\to\sqrt u$ now gives (2).

Fix a positive integer $h$ and bounded continuous $\varphi$ on $\mathbb R_+^h$. Let
$$
 H_j=\varphi(G_{j-h+1}/i,\ldots,G_j/i),\qquad j\ge h,
$$
and set $H_j=0$ for smaller indices. Write $\Phi(u)$ for the mean of $\varphi$ on $h$ iid exponentials of rate $\rho(u)$. We claim that for $0<a<b$,
$$
 \frac1i\sum_{2\sqrt a\,i<j\le 2\sqrt b\,i}\mathbb E H_j
 \ \longrightarrow\ \int_a^b\rho(u)\Phi(u)\,du .
 \tag{3}
$$

To see this, let $U$ be uniform on $[a,b]$ independent of the process. By (2) and integration of bounded continuous functionals, the point process at $U$ converges in law to the mixture corresponding to $\rho(U)$. Its count
$$
 Z_i=N(U i^2)-N(U i^2-i)
$$
in the last unit interval after scaling converges in distribution. Its expectations converge too:
$$
 \int_a^b \mathbb E[N(ui^2)-N(ui^2-i)]\,du
 =\int_{b-1/i}^b\mathbb E N(ui^2)\,du
 -\int_{a-1/i}^a\mathbb E N(ui^2)\,du
 \longrightarrow 2\sqrt b-2\sqrt a
$$
by (1) and monotonicity. This is exactly the integral of the limiting intensity, so $Z_i$ is uniformly integrable.

Now sum the marks $H_j$ over points of the last unit interval. This is an almost surely continuous functional at a limiting configuration: there are no ties or points at the endpoints and finitely far to the left one finds all required predecessors. For a finite configuration with too few predecessors one may assign arbitrary bounded marks to those points; this convention does not affect continuity at the limit. The sum is bounded by $\|\varphi\|_\infty Z_i$, so expectations converge. In a homogeneous Poisson process, the expected sum over a unit interval is $\rho\Phi$: by the Poisson summation (Mecke) formula, inserting a point at a prescribed position leaves the process to its left unchanged, with the preceding $h$ gaps iid exponentials of rate $\rho$. Thus
$$
 \int_a^b\mathbb E\sum_{ui^2-i<X_j\le ui^2}H_j\,du
 \longrightarrow \int_a^b\rho(u)\Phi(u)\,du.
$$
Each point strictly inside the range contributes for a $u$-interval of length $1/i$, except at the ends. Replacing the left side by $i^{-1}\mathbb E\sum_{ai^2<X_j\le bi^2}H_j$ costs at most $\|\varphi\|_\infty/i$ times the expected counts in the two width-$i$ boundary strips, which is $o(1)$ by (1). Finally replace the random endpoint ranks by $\lfloor 2\sqrt a\, i\rfloor,\lfloor 2\sqrt b\, i\rfloor$ at the same $o(1)$ cost by (1). This proves (3).

For coordinatewise increasing $\varphi$, the expectations of $H_j$ are nondecreasing for $j\ge h$ by the shifted order proved in the main proof. Divide (3) by the limiting number of terms divided by $i$, namely $2\sqrt b-2\sqrt a$. Taking intervals with $b<1/4$ and $a>1/4$ respectively gives lower and upper bounds on the limiting expectations at $j=i$. Shrink these intervals to $1/4$ from either side. Since $\Phi$ is continuous, both bounds give $\Phi(1/4)$. Bounded continuous increasing tests determine the joint law (approximate upper orthants and use inclusion-exclusion; tightness also follows from the moment bounds). Hence
$$
 (G_{i-h+1},\ldots,G_i)/i\ \Longrightarrow\
 \text{\(h\) iid exponentials of rate 2}.
 \tag{4}
$$
This is a fixed-index statement. The main proof gives in addition $\mathbb E G_i/i\to1/2$ and $\mathbb E G_i^2/i^2\to1/2$.

## 2. A finite chain with equilibrium input

Consider $h$ sites with nonnegative masses. At a site of mass $g$, marks $0<v<g$ occur with intensity $dv\,dt$, reducing it to $v$ and transferring $g-v$ to the next site (discarded after site $h$). There is **no drift**. At the first site add mass $a>0$ with Poisson intensity $e^{-2a}\,da\,dt$, independently of all site drivers.

If the initial masses are independent exponentials of rate 2, the process is stationary and the departures at the last site form a Poisson process of rate $1/2$. Here is a verification. The product density is $2^h e^{-2\sum g_j}$. An interior transfer of amount $a$ has rate measure $da$ up to the sending mass, preserves this density and has Jacobian one at fixed $a$. Its reverse has the same rule with the direction reversed. An input of mass $a$ increases the total mass by $a$ and its rate factor $e^{-2a}$ gives exactly the density ratio; the reverse is removal with intensity $da$ below the current mass. Likewise the final removals reverse to independent input at site $h$. The total exit rate in either direction at a state is $1/2+\sum g_j$. Thus path densities, including holding factors, agree after time reversal with the system running in the opposite direction from the same product law. Both processes are nonexplosive, since total mass on finite intervals is bounded by initial mass plus the finite input. This proves stationarity and identifies the last-site departures with the reversed Poisson input.

## 3. Tagged jumps on a fixed time window

In the stationary gap process of the main proof use time $s=t/i$ and masses $Y_j(t)=G_j(t/i)/i$. The rule in §2 now holds at each site, with drift $Y_j/i$ and inputs from the preceding site only. This scaling leaves the mark intensity $dv\,dt$ unchanged. For $T>0$ let $J_i(T)$ count jumps at site $i$ during $0\le t\le T$. We claim
$$
 J_i(T)\Longrightarrow \mathrm{Poisson}(T/2),
 \qquad \mathbb E J_i(T)\longrightarrow T/2 .
 \tag{5}
$$
The mean follows from stationarity and $\mathbb E G_i/i\to1/2$.

For the law, keep the last $h$ sites $i-h+1,\ldots,i$, suppress all input to the first of them and use the original initial masses and site drivers. Attractiveness makes these truncated masses no larger than the original ones. A difference in counted jumps at the last site requires a time-ordered sequence of active original marks, one at each of these $h$ sites from left to right. Indeed a disagreement can only enter through the left boundary, move right at such a mark, and affect the last count at a last-site mark. With $H>0$ the probability of this is bounded by
$$
 T\sum_{j=i-h+1}^i \mathbb E[Y_j(0)\mathbf1_{\{Y_j(0)>H\}}]
 +\frac{(HT)^h}{h!}.
 \tag{6}
$$
The first term bounds the probability of an active mark while the mass at the site where that mark acts exceeds $H$. Otherwise all the marks in the sequence have height at most $H$, and the second term is the expected number of time-ordered choices in the independent height-$H$ driver strips.

For fixed $h,T$, the no-input truncated system converges to the no-input version of §2 on these $h$ sites, by (4) and vanishing drift. To see the continuity explicitly, couple the initial vectors to converge almost surely, and use the same independent drivers. On a given finite horizon initial total masses are bounded along the sequence and grow by at most $e^{T/i}$. Thus only finitely many candidate marks need to be considered, and almost surely no mark in the limiting system lies exactly on a current mass. Induction over these marks gives convergence of the states and eventually identical jump counts.

To compare the limiting no-input system to the stationary open system in §2, repeat (6) with $h$ exponential masses. This works even though the open input jumps, since it is only the propagation from the first site onward that requires marks. Also for every fixed $h,H$ the first term of (6) converges to $Th\,\mathbb E[E\mathbf1_{\{E>H\}}]$ with $E$ exponential of rate two, by (4) and uniform integrability of the individual masses (bounded second moments). Take $H=\sqrt h$ and let $h\to\infty$ after $i\to\infty$. Both the limiting first term and $(HT)^h/h!$ tend to zero. The open system has the indicated Poisson output, proving (5).

## 4. Long windows, the active interval and fixed sample size

For each fixed $L>0$,
$$
 J_i(iL)/i\longrightarrow L/2\quad\text{in }L^1 .
 \tag{7}
$$
In fact, split $[0,iL]$ into intervals of length $T$ and a remainder. By the triangle inequality and stationarity, the limsup of the mean absolute deviation in (7) is at most
$$
 \frac{L}{T}\,\mathbb E|\mathrm{Poisson}(T/2)-T/2|\le\frac{L}{\sqrt{2T}}.
$$
Here (5) gives convergence of first absolute deviations for fixed $T$ (the counts are nonnegative and their means converge); the remainder has expected count $O(T)$ before dividing by $i$. Send $T\to\infty$. No independence between the intervals was used.

Return to the Poissonized patience stream on the unit label interval, and denote its pile count at time $t$ by $S^P_t(i)$. For fixed $b>a>1/4$, with probability tending to one the $i$th pile is already present at time $a i^2$, by (1). From that time on, on this event, it receives exactly the jumps of the $i$th top of the half-line process: its position is at most one, can only decrease in unscaled coordinates, and points of larger label cannot affect it. The logarithmic time interval has length $\log(b/a)$, corresponding to $i\log(b/a)$ in the time variable of §3. Hence by (7) and stationarity
$$
 \frac{S^P_{bi^2}(i)-S^P_{ai^2}(i)}i
 \longrightarrow \tfrac12\log(b/a)\quad\text{in probability}.
$$
By the Poisson mean result in §2 of the main proof, $\mathbb E S^P_{ai^2}(i)/i\to\tfrac12\log(4a)$. Let $a\downarrow1/4$ and use Markov's inequality for the earlier count. It follows that
$$
 S^P_{bi^2}(i)/i\longrightarrow \tfrac12\log(4b)
 \quad\text{in probability}.
$$
By monotonicity and continuity of the limit, this holds too for $b_i\to b>1/4$. Use Poisson times $n\pm n^{3/4}$ on the same iid stream, as in the main proof, and $b=1/\theta^2$. Sandwiching gives the asserted convergence in probability at deterministic size $n$.

Finally each time pile $i$ is selected its top drops from its previous value, using 1 for an absent pile. At most $\sqrt n$ drops can exceed $1/\sqrt n$ because the total decrease is at most one. At any step the conditional probability of a positive drop of size at most $1/\sqrt n$ is at most $1/\sqrt n$, by the uniform label law. Thus the number of smaller drops is stochastically bounded by a $\mathrm{Binomial}(n,1/\sqrt n)$ variable (or iterate conditional exponential moments). This gives bounded moments of all fixed orders of $S_n(i)/\sqrt n$; for example the normalized binomial has exponential moment at argument one at most $\exp(\sqrt n(e^{1/\sqrt n}-1))$. Uniform integrability proves the theorem for every finite $p\ge1$.

