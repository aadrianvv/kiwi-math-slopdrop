# Exact time scale for the first large density fluctuation of independent walks

December 18, 2026. In [Asselah–Dai Pra 2000, §8 question (1), p. 390](https://www.numdam.org/item/AIHPB_2000__36_3_367_0.pdf#page=25), the exponential time scale of the first large particle-density fluctuation was known within constant factors, but even existence of the exact scale limit was left open. The result below computes the constant explicitly in every dimension \(d\ge2\), and gives an exact infinite-interface probability representation of the dimension-one constant, including its existence and positivity. It uses their exponential approximation and their two-sided scale bound, not any conjectured tail or moment estimate. Focused searches for the precise paper, question, extremal-index and exact-constant variants found no exact match. Questions (2) and (3) of their §8 are not claimed here.

Let independent continuous-time simple symmetric random walks on \(\mathbb Z^d\) jump at total rate one, started from the stationary product Poisson law \(\nu_\rho\) of density \(\rho>0\). Let \(\Lambda_n=\{1,\dots,n\}^d\), \(K_t=\eta_t(\Lambda_n)\), and \(\ell=\lfloor\rho'n^d\rfloor+1\) for fixed \(\rho'>\rho\). Set \(T_n=\inf\{t>0:K_t\ge\ell\}\). Let \(\beta_n\) be the [Theorem 1](https://www.numdam.org/item/AIHPB_2000__36_3_367_0.pdf#page=4) normalization under which \(T_n/\beta_n\) converges in law to the rate-one exponential (and for which \(\beta_n n^{d-1}\nu_\rho(K=\ell)\) is bounded above and below by positive constants).

For \(d\ge2\),
\[
 \boxed{\displaystyle\lim_{n\to\infty}\beta_n n^{d-1}\nu_\rho(K=\ell)
                =\frac1{\rho'-\rho}.}
 \tag{1}
\]
For \(d=1\), consider two independent copies of the **interface process** of rate-one walks on \(\mathbb Z\), each started from independent Poisson variables of means \(\rho\) on \((-\infty,0]\) and \(\rho'\) on \([1,\infty)\). Add one extra walker at site 1 in the first copy. On each copy record the integrated signed current across \((0,1)\) after time zero, with \(0\to1\) positive; let \(J(t)\) be the sum of the two currents, with \(J(0)=0\). Define
\[
 \theta_1=P(J\text{ has no jump }-1\to0\text{ at any time }t>0).
 \tag{2}
\]
These currents are well-defined locally at finite times; \(\theta_1>0\), and the limit in (1) is \(1/(\rho'\theta_1)\) when \(d=1\). No closed elementary form of (2) is asserted.

## 1. Upcrossing intensity and the post-upcrossing law

An upcrossing is a jump \(K_{t-}=\ell-1\) to \(K_t=\ell\). Its stationary intensity is
\[
 \gamma_n=\rho n^{d-1}\nu_\rho(K=\ell-1)
          =(\ell/n^d)n^{d-1}\nu_\rho(K=\ell).
 \tag{3}
\]
Indeed there are \(2d n^{d-1}\) oriented boundary edges into the box, each rate \(1/(2d)\) per particle; the exterior configuration is independent of \(K\). Rate biasing at such a jump selects the entrance edge uniformly, size-biases the exterior occupancy at its tail, and conditions the inside total to be \(\ell-1\). Removing the jumping particle from the exterior leaves the original product Poisson law there. The other \(\ell-1\) inside walkers have independent uniform positions in the box. Thus under the post-upcrossing Palm law one starts independent walks from these two independent populations plus one extra entrant at the chosen inside endpoint. These facts follow equivalently by the jump-rate Campbell formula and Poisson size bias at the departure site. Counting boundary jumps has finite expectation on bounded intervals, so all sums below can also be proved first on bounded intervals using the predictable jump rates and monotone convergence.

Put \(m=n^d,\ k=\ell-1\), and, for a single walk \(S\), let
\[
 L_n(t)=\sum_{x\in\Lambda_n}P_x(S_t\notin\Lambda_n).
\]
In the Palm law the total in the box at time \(t\) has the form \(k-X+Y+I\), where \(X\) is binomial \((k,L_n(t)/m)\), \(Y\) is Poisson of mean \(\rho L_n(t)\), and \(I\in\{0,1\}\) accounts for the entrant. Symmetry and mass conservation identify the outside contribution's mean. Conditional on the chosen entrance endpoint, the three terms are independent.

Let \(r_n(t)\) be the Palm mean rate of upcrossings at time \(t>0\). Uniformly in the entrance edge,
\[
 r_n(t)\le C n^{d-1} P_{\mathrm{Palm}}(K_t\ge k).
 \tag{4}
\]
To see this for each exterior site weighting the rate, the residual Poisson population at that site is independent of the box total and has mean at most \(\rho\). For an inside-origin walker conditioned to be at that exterior site, remove its box contribution (which is zero there); all other particles remain independent, and their chance of a high count is bounded by the unrestricted high-count chance by monotonicity. The sum over these walkers of their probabilities of being at a specified site is at most \(k/m\): each started uniformly in the box and the heat kernel conserves total mass over starts. The entrant is bounded similarly, with coefficient at most one. Thus the expected site occupancy times the high-count indicator is at most \((\rho+k/m+1)P_{\rm Palm}(K_t\ge k)\). Sum over the entering edges and use the rate \(1/(2d)\).

## 2. Both time ranges of the Palm return estimate

A fixed small positive exponential tilt in the binomial/Poisson formula gives
\[
 P_{\mathrm{Palm}}(K_t\ge k)\le C e^{-c L_n(t)}.
 \tag{5}
\]
Indeed for tilt \(s>0\) the bound is \(e^s\exp\{L_n(t)[\rho(e^s-1)+(k/m)(e^{-s}-1)]\}\), whose bracket is strictly negative for sufficiently small fixed \(s\) and large \(n\), since \(k/m\to\rho'>\rho\). The lower bound
\[
 L_n(t)\ge c_d n^{d-1}
 \begin{cases}
 t,&0\le t\le1,\\
 \min(\sqrt t,n),&t\ge1
 \end{cases}
 \tag{6}
\]
needs only one coordinate. For a displacement \(z\) in that coordinate, exactly \(\min(|z|,n)\) of its \(n\) possible starts exit in that coordinate; sum also over the other coordinates. For \(t\le1\), the probability of exactly one coordinate jump is bounded below by \(c_dt\). For \(t\ge1\), the coordinate displacement has second moment \(t/d\) and fourth moment \(t/d+3(t/d)^2\). Paley–Zygmund bounds its probability of magnitude at least \(c_d\sqrt t\) from below uniformly. This proves (6).

Use \(D_n=n^6\) as a polynomial cutoff. From (4)–(6), for \(d\ge2\) the Palm expected number of further upcrossings between \(B/n^{d-1}\) and \(D_n\) has limsup at most \(C e^{-cB}\) as \(n\to\infty\). Integrate the exponential in \(n^{d-1}t\) up to time 1; the rest is a polynomial times \(e^{-c n^{d-1}}\). For \(d=1\) the corresponding interval is \([B,D_n]\), and its expected count has limsup at most \(C\int_B^\infty e^{-c\sqrt t}dt\) for \(B\ge1\), by splitting at \(n^2\). Both bounds vanish as \(B\to\infty\).

At every time \(t\ge D_n\), a different bound holds:
\[
 r_n(t)\le C\gamma_n.
 \tag{7}
\]
Indeed the chance for a uniform inside origin to be inside at time \(t\) is at most \(C m(t+1)^{-d/2}\) by the lattice heat kernel bound (e.g. the product Fourier bound for the rate-\(1/d\) coordinate walks). Its product with \(k\) is bounded uniformly for \(t\ge n^6\). Thus \(K_t\) is stochastically bounded by the sum of independent \(Z\sim\operatorname{Poi}(\rho m)\), a binomial \(W\) with mean uniformly bounded, and one. The binomial has a uniformly bounded exponential moment at every fixed argument. For \(Z\) of mean \(\mu\) and \(j\le k\), \(P(Z\ge j-1)\le(1+j/\mu)P(Z\ge j)\) by comparing the Poisson masses at \(j-1\) and \(j\). Iterating gives \(P(Z\ge k-W-1)\le (1+k/\mu)^{W+1}P(Z\ge k)\) for every \(W\), including \(W\ge k\). Since \(k/m\to\rho'>\rho\), the geometric bound on the tail mass ratios above \(k\) gives \(P(Z\ge k)\le C P(Z=\ell)\). Take expectations and use (3)–(4) to prove (7).

## 3. The short Palm window and the escape factor

Define \(\theta_n\) to be the Palm probability of no further upcrossing in \((0,D_n]\). For \(d\ge2\), on scaled time \(t=s/n^{d-1}\) in a fixed window \(0\le s\le B\), the positive and negative crossing processes jointly converge to independent Poisson processes of rates \(\rho,\rho'\), respectively. Here is a direct proof, not a Markov assumption on the original count \(K_t\).

Consider first jumps crossing the box boundary, from ordinary initial particles only. For the outside Poisson population, such marked times are a Poisson process with intensity \(\rho n^{d-1}e^{-t}dt\). For the \(k\) uniform initial inside walkers, the probability density per walker for a first outward jump is \(n^{-1}e^{-t}dt\). On the scaled interval each is an independent rare point, yielding a Poisson process of limiting rate \(\rho'\) by the binomial law conditional on its count and the independent continuous positions. The two initial populations are independent. First jumps not crossing have not been counted. To bound crossings of a walker that has previously jumped, initial mean occupation per site is uniformly bounded. Summing the joint probability of a walk ending at a specified exit tail at time \(t\) and having made at least one prior jump over all its initial sites gives \(1-e^{-t}\), by translation invariance conditional on the jump count. Thus the expected pre-jumped occupation of each boundary tail is \(O(t)\) for the ordinary particles. Their expected number of such crossings is \(O(n^{d-1}(B/n^{d-1})^2)=o(1)\). The one entrant jumps in this interval with probability \(o(1)\). This proves the convergence of the entire finite-window list of crossings with signs and times, with no tied limiting times.

Starting just after the entrance, the centered count is zero. Its limiting process on this scale only jumps \(\pm1\); a new upcrossing is a transition \(-1\to0\). In the infinite-time limit the walk of rates \(\rho,\rho'\) drifts to \(-\infty\) and reaches \(-1\) almost surely; from there its probability ever to return to zero is \(\rho/\rho'\), by the usual biased simple-walk gambler's ruin formula. The estimate after (6) lets the fixed-window convergence be followed by \(B\to\infty\), yielding \(\theta_n\to1-\rho/\rho'\) for \(d\ge2\).

In dimension one, use ordinary time in a fixed window \([0,B]\). In every fixed finite neighborhood of the two box endpoints, the multinomial inside field converges jointly to independent Poisson variables of mean \(\rho'\); the residual outside variables already have mean \(\rho\) independently. Given the entrance at one endpoint the entrant contributes exactly as in (2); the other choice is the reflection of these two copies and has the same total-current law. The two boundary neighborhoods become disjoint and converge independently. Ignoring particles initially more than \(R\) sites from a boundary changes the probability of any crossing through time \(B\) by \(o_R(1)\) uniformly in \(n\): the initial intensity per site is uniformly bounded and the union bound sums at most \(C\sum_{j\ge R}P(\operatorname{Poi}(B)\ge j)\), as distance \(j\) requires at least \(j\) jumps. Now localize first and send \(n\to\infty\), then \(R\to\infty\), to get finite-window convergence to the two interfaces. The dimension-one late-window estimate after (6) lets \(B\to\infty\) and proves \(\theta_n\to\theta_1\). The positivity of this last constant follows below and is not assumed.

## 4. Identifying the mean exponential scale without a new Poisson approximation

Call an upcrossing a cluster end if there is no later upcrossing within \(D_n\). In an interval \(I=[0,L]\) its count \(C_I\) has mean \(L\gamma_n\theta_n\) by stationarity and the entrance Palm identity. Any two cluster ends differ in time by more than \(D_n\). Bounding their count by the raw upcrossing pairs with that separation and applying the Palm rate bound (7) gives \(E[C_I(C_I-1)]\le C L^2\gamma_n^2\). Consequently
\[
 P(C_I>0)=L\gamma_n\theta_n+O(L^2\gamma_n^2).
\]
An upcrossing in \(I\) but no end in \(I\) forces a new upcrossing in \((L,L+D_n]\): use the last upcrossing in \(I\). That extra probability is at most \(D_n\gamma_n\). Initial membership in the rare event contributes at most \(\nu_\rho(K\ge\ell)\). Both errors tend to zero, as the stationary rare tail is exponentially small in \(n^d\). Thus, for \(t>0\) fixed and \(L=t\beta_n\),
\[
 1-e^{-t}=\lim_{n\to\infty}P(T_n\le L),\qquad
 P(T_n\le L)=t\beta_n\gamma_n\theta_n+O(t^2)+o(1).
 \tag{8}
\]
The \(O(t^2)\) constant uses the original two-sided bound on \(\beta_n\gamma_n\). Along every convergent subsequence of this bounded positive product, send \(n\to\infty\), then \(t\downarrow0\), in (8). Its subsequential limit times the limit of \(\theta_n\) must be one. This proves in particular \(\theta_1>0\); all subsequences give \(\beta_n\gamma_n\to1/\theta_d\) with \(\theta_d=1-\rho/\rho'\) for \(d\ge2\) and (2) in \(d=1\). Equation (3) gives the asserted normalization constants.