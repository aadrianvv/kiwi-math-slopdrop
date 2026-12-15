# The common limit for online random-weight spanning trees

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

## Statement

Give the edges of $K_n$ independent uniform $[0,1]$ costs and present them in independent uniform random order. Decisions are irrevocable and the accepted edges must form a spanning tree. Write $C_n$ for the infimum of expected cost. In a second model each edge independently receives a Poisson random measure with intensity $dt\,dw$ on $[0,1]\times[0,\infty)$; an atom offers that edge at time $t$ for price $w$. Decisions use only the history and the current offer, as usual (predictable acceptance rules with the current mark as argument); write $P_n$ for the analogous infimum.

**Theorem.** Both sequences converge to the same constant $c$. The deterministic finite-dimensional control problems $V_d$ below determine it with certified error:
$$
 V_d\le c\le \frac{d}{d-1}V_d+\frac{32d}{d^2+1}
 \qquad(d=2,3,\ldots).
$$
In particular $c=\sup_{d\ge2}V_d=\lim_{d\to\infty}V_d$ and $c$ is computable to any prescribed accuracy. Explicitly,
$$
 1.88575=\frac{7543}{4000}\le c\le\frac{23}{12}=1.91666\ldots.
$$
The exact answer here is an effective variational formula, not a closed form or an assertion about classical solutions of an infinite-dimensional PDE.

[Aldous, Angel and Berestycki (2008)](https://www.stat.berkeley.edu/~aldous/Research/OP/Beres2008.pdf), §§1–2, formulated these models, gave a partition recursion in the Poisson case and suggested a limiting PDE. [Aldous's problem page](https://www.stat.berkeley.edu/~aldous/Research/OP/online_zeta3.html) asks for convergence and the value. For related bounds and models see [Frieze and Pegden](https://arxiv.org/abs/1605.06072), especially Theorem 1.6 and §7.1. The proof here uses capped component sizes, a bounded price window, and a separate completion rule. It never assumes that optimal online policies converge, that their induced partitions are independent of unseen edges, or that a giant component evolves uniquely.

## 1. A deterministic problem

For an integer $K\ge1$, let
$$
 {\cal S}_K=\{z_i\ge0: 1\le i\le K,\ \sum_{i\le K}i z_i\le1\},\qquad
 p_i=i z_i,\qquad p_\infty=1-\sum_{i\le K}p_i .
$$
Here $z_i$ tracks the number of components of size $i$ divided by $n$. The extra class collects vertices, **not** components, in components larger than $K$. Write $\mathbf e_i$ for coordinate vectors, setting $\mathbf e_i=0$ for $i>K$ and $i=\infty$. The types $e=(i,j)$ have $1\le i\le K$ and $j\in\{i,\ldots,K,\infty\}$; put
$$
 D_e(z)=\frac{p_i p_j}{1+\mathbf1_{i=j}},\qquad
 v_e=\mathbf e_{i+j}-\mathbf e_i-\mathbf e_j,\qquad i+\infty=\infty.
$$
Merging two large components changes no tracked coordinate.

For a measurable control $0\le a_e(t)\le A$, start at $z(0)=\mathbf e_1$ and solve
$$
 \dot z=\sum_e v_eD_e(z)a_e(t),\qquad
 J(a)=\int_0^1\frac12\sum_eD_e(z(t))a_e(t)^2\,dt
       +\lambda\sum_{i\le K}z_i(1).
 \tag{1}
$$
This bounded polynomial vector field on the simplex is uniformly Lipschitz there. On a zero-coordinate face there is no loss from that coordinate, and the total small mass cannot increase. More explicitly, total loss from coordinate $i$ per unit time is at most $i A z_i$; Euler steps of length at most $1/(KA)$ preserve the simplex, also for interval-averaged controls. These facts give existence, invariance and uniqueness (equivalently, use the standard Lipschitz ODE theorem and approximation by step controls).

Set
$$
 \lambda=32d,\qquad K=d^2,\qquad A=4\lambda K,\qquad
 V_d=\inf_a J(a).
 \tag{2}
$$
The infimum is unchanged by restriction to piecewise constant controls: bounded measurable controls are approximable in $L^1$, and the trajectory and integrated cost are continuous under this approximation by Gronwall's inequality. We give an effective, two-sided discretization in §5.

## 2. Bounded offers and the control limit

Fix $K$ and a finite price-window parameter $B$ independent of $n$. Consider *any* adapted forest process which accepts only offers of price at most $B/n$. It need not finish a tree, and it may use all observed information, including outside this window. Let $Z_i$ be the number of its components of size $i$ divided by $n$. Only joining offers have an effect. We count the cost of accepted joins having at least one small component; other costs are nonnegative.

We claim that there are random measurable controls $a\in[0,B]$ such that, writing $z^a$ for the ODE path with the realized control,
$$
 \mathbb E\sup_{t\le1}\|Z(t)-z^a(t)\|_1=o(1),\qquad
 \mathbb E[\text{counted cost}]\ \ge\
 \mathbb E\int_0^1\frac12\sum_e D_e(z^a(t))a_e(t)^2\,dt-o(1).
 \tag{3}
$$
Errors here are uniform over policies for fixed $K,B$. Conversely, for a given deterministic step control on any fixed initial time interval, accepting exactly the type-$e$ joins priced at most $a_e(t)/n$ and no other offers realizes (3) on that interval with equality up to $o(1)$ in the cost. Ends of time intervals in the discrete model may be rounded by one step.

**Random order.** Write $M=\binom n2$. Before step $k+1$, $0\le k<M$, the next edge is uniform over the $r=M-k$ unseen edges conditionally on the past. Let $q_{e,k}$ be its conditional probability of being a joining edge of type $e$ and set
$$
 D^n_{e,k}=(M/n^2)q_{e,k}.
$$
On the time cell $[k/M,(k+1)/M)$ use the pre-step state $Z$ and average the rule of acceptance, given that type, over eligible unseen edges and any fresh randomness, at price $x/n$. Denote this function of $x\in[0,B]$ by $b_e(x)\in[0,1]$, zero for absent types. Set $a_e=\int_0^B b_e(x)\,dx$. For $n>B$ the conditional mean increment and conditional expected counted cost on the cell are respectively
$$
 M^{-1}\sum_e v_eD^n_{e,k}a_e,\qquad
 M^{-1}\sum_eD^n_{e,k}\int_0^B x b_e(x)\,dx.
$$
The integral in the second expression is at least $a_e^2/2$ by filling the cheapest segment first. For threshold policies one uses the prescribed control even on absent types, where its coefficient is zero.

Uniformly over adaptive partitions,
$$
 \mathbb E\int_0^1\sum_e|D^n_e-D_e(Z)|\,dt=o(1).
 \tag{4}
$$
Indeed, for each fixed partition and type, the number of its eligible edges still unseen at step $k$ is hypergeometric with mean $r/M$ times its total number of eligible edges. For $r\ge n^{3/2}$ the probability of an error in the fraction of the $r$ edges exceeding $n^{-1/8}$ is at most $2\exp(-2r n^{-1/4})$ by sampling-without-replacement Hoeffding. A union bound over at most $n^n$ partitions, all types and all steps tends to zero. On the full graph the eligible edge count divided by $n^2$ is $D_e(Z)$ up to $O_K(1/n)$: for like sizes $i$ subtract $i^2$ times the number of such components divided by $2n^2$. The remaining time cells have total length $O(n^{-1/2})$ and bounded coefficients. This proves (4).

The centered increments of each coordinate have total second moment $O_B(1/n)$ since each step changes it by at most $2/n$ with probability at most $B/n$. Doob's inequality gives an $o(1)$ maximal error in mean, with an additional $O_{K,B}(M^{-1})$ for a fractional drift cell. Now (4) and Gronwall give the first assertion of (3); the second follows by the same coefficient replacement. For deterministic step controls the cell rounding affects only $O(1)$ cells at discontinuities, and the price integral is exactly $a_e^2/2$.

**Poisson offers.** Here $D^n_e$ is the full number of eligible edges of that type divided by $n^2$, hence has just the $O_K(1/n)$ correction above. With $x=nw$ the predictable offer intensity of this type is $nD^n_e\,dt\,dx$. Average the predictable acceptance indicator over the eligible edges at the given price, just as above. The compensator of $Z$ has density $\sum_e v_eD^n_e a_e$, and that of the counted cost has density $\sum_eD^n_e\int x b_e(x)\,dx$. The martingale for each coordinate has expected quadratic variation $O_B(1/n)$ since the total offer rate in the window is $O(nB)$. This proves (3) identically. Only finite-intensity windows are used in these estimates.

**Lower comparison.** Simulate any policy ending in a tree, but retain in a shadow forest only its accepted edges of price at most $\lambda/n$. If $h$ edges of the tree were discarded, the shadow has exactly $h+1$ components. Thus its terminal small-component penalty is at most $\lambda(h+1)/n$, covered by discarded cost plus $\lambda/n$. Every retained edge still joins distinct components. This is an adapted forest as in (3), even if the original policy used arbitrarily high prices. Since each realized control has value at least $V_d$, we have
$$
 \liminf_n C_n\ge V_d,\qquad \liminf_n P_n\ge V_d .
 \tag{5}
$$

## 3. Finishing a forest

Fix $0<\delta<1$. We will run bounded offers on the first $1-\delta$ of the horizon and finish in the remaining part. If $b$ is the number of components minus one at this switch, we need additional expected cost at most
$$
 \frac{32}{\delta}\,\mathbb E[b/n]+o(1).
 \tag{6}
$$
In the random-order model the prefix policy is supplemented by a negligible safety rule described below. Estimate (6) is unconditional, not a claim for every possible prefix.

**Random order.** Take $R=\lceil\delta M\rceil$, $r_0=\lceil200 n\log n\rceil$, so eventually $r_0<R$. At **every** step, including the prefix, override a rejection if it would make completion impossible: keep the union of the accepted forest and the unseen graph connected. If deletion would disconnect it, the current edge joins distinct components of the forest and accepting it preserves the invariant. This is implementable since the unseen edge set is known. When $R\ge r>r_0$ edges remain before an offer, accept a joining edge at price at most
$$
 h_r=\frac{16M}{nr}
$$
as well as any forced edge. With $r_0$ edges left, take all joins. Thus the output is always a tree.

With probability at least $1-\varepsilon_n$, $\varepsilon_n=O(n^{-10})$, for every $r\ge r_0$ and every nontrivial cut with side of size $s\le n/2$, the unseen graph has at least $r s(n-s)/(2M)$ cut edges. Indeed the hypergeometric mean is $r s(n-s)/M\ge 200s\log n$, and the lower-tail probability at half the mean is at most $n^{-25s}$. Sum over $s$, at most $n^s$ sets and at most $M+1$ times. On this event the unseen graph alone remains connected through $r=r_0$; no earlier safety override is needed. Prefix trajectories and costs are therefore changed by $o(1)$ in normalized state and expected cost (any forest costs at most $n$), and the expected cost of overrides above $r_0$ is also $o(1)$.

Let $b_r$ denote the current number of components minus one just before the offer with $r$ edges remaining. When the *current* graph satisfies the cut bounds, summing over component cuts shows that at least
$$
 \frac{r}{4M}\sum_{C}|C|(n-|C|)\ \ge\ \frac{rn b_r}{4M}
$$
remaining edges join distinct components, because $n-|C|\ge b_r$. The next edge is conditionally uniform; $h_r\le1$ for large $n$. Thus in the tail the conditional expected decrement is at least $4 b_r/r$ on this current, past-measurable good event. On failure it is nonnegative. It follows that
$$
 \mathbb E b_{r-1}\le(1-4/r)\mathbb E b_r+4n\varepsilon_n/r,\qquad
 \mathbb E b_r\le (r/R)^4\mathbb E b_R+n\varepsilon_n
 \quad(r_0\le r\le R),
$$
using $1-4/r\le(1-1/r)^4$. In particular $\mathbb E b_{r_0}=o(1)$, covering the whole final stage at unit price. Apart from overrides the expected earlier tail cost is at most
$$
 \begin{aligned}
 \sum_{r=r_0+1}^R h_r\,\mathbb E(b_r-b_{r-1})
 &\le h_R\,\mathbb E b_R+
  \sum_{r=r_0+1}^{R-1}(h_r-h_{r+1})\mathbb E b_r\\
 &\le\frac{32 M}{n R}\mathbb E b_R+o(1).
 \end{aligned}
$$
Here $\sum_{r<R}r^4/(r(r+1))\le R^3$ and $n\varepsilon_n h_{r_0}=o(1)$. This proves (6).

**Poisson offers.** At remaining time $u$ accept joining edges priced at most $16/(nu)$. With $b(u)$ components in excess of one, at least $nb(u)/2$ edges join distinct components, so the join rate is at least $8b(u)/u$. Integrating the mean drift on intervals bounded away from $u=0$ gives
$$
 \mathbb E b(u)\le (u/\delta)^8\mathbb E b(\delta).
$$
Hence a tree is completed almost surely before the end: the integer-valued deficit decreases to zero. The same summation by parts, or integration against its decreasing-in-time counting process, bounds expected cost by
$$
 \frac{16}{n}\left[\frac{\mathbb E b(\delta)}{\delta}
    +\int_0^\delta \frac{\mathbb E b(u)}{u^2}\,du\right]
 \le \frac{32}{n\delta}\mathbb E b(\delta).
$$
The rule is locally finite on every interval ending before time one.

## 4. The squeeze

Take $\delta=1/d$, $T=1-\delta$. For a deterministic step control $a$ in (1), run the thresholds $a_e(t/T)/(Tn)$ up to time $T$, taking no large–large joins except for the safety rule. In random order take $M-R$ prefix steps. This is a fixed bounded window $B=A/T$. By (3), time change and the safety estimate, the expected prefix cost is the running part of $J(a)$ divided by $T$, up to $o(1)$, and the final normalized small counts converge in mean to $z^a(1)$. There are at most $n/(K+1)$ large components. By (6), the tail costs at most
$$
 \lambda\sum_i z_i^a(1)+\frac{\lambda}{K+1}+o(1).
$$
Taking the infimum over step controls proves
$$
 \max(\limsup_n C_n,\limsup_n P_n)
 \le \frac{V_d}{T}+\frac{\lambda}{K+1}.
 \tag{7}
$$
For fixed $d=2$ this gives a finite upper bound even from the zero control. By (5) all $V_d$ are thus bounded uniformly. Subtract (5) from (7) and send $d$ to infinity. This proves convergence of both models and the variational formula.

## 5. Effectivity

The following elementary approximation, not an efficiency assertion, makes (1) a two-sided prescription. Write $F(z,a)$ and $L(z,a)$ for the drift and running integrand. On the compact domains, choose an integer $H\ge 1$ bounding $\|F\|_1$, $|L|$ and the Lipschitz constants of $F,L$ in the state ($\ell^1$) and in controls ($\ell^\infty$). One can simply sum the absolute coefficient bounds of their polynomials and first partials, replacing each variable in every monomial by $\max(1,A)$.

Use $N\ge KA$ equal steps, controls in $\{0,1/N,\ldots,A\}$ (here $A$ is integral), Euler state updates, left-state running charges and the same terminal penalty. Minimize over this finite set by enumeration, obtaining a rational number $W_N$. For any measurable control, average it on each cell and round the averages down to this grid. Relative to the exact solution at cell endpoints the Euler errors satisfy
$$
 u_0=0,\qquad u_{k+1}\le(1+H/N)u_k+(H^2+H)/N^2.
$$
Indeed, the drift is affine in the control, state motion is at most $H/N$ in one cell and rounding changes each control by at most $1/N$. All Euler states are in the simplex by §1. Thus $u_k\le U/N$ for $U=(H^2+H)3^H$. Freezing the exact state at each cell start, **averaging cannot raise the running cost** by convexity in the control. Including freezing, rounding, state error and terminal error gives
$$
 W_N\le V_d+\frac{H^2+H+(H+\lambda)U}{N}.
$$
Conversely use the minimizing grid controls piecewise constantly; the freezing and state estimates apply in the other direction with no averaging loss. The same error bounds $|W_N-V_d|$. Choosing $d$ sufficiently large and then $N$ sufficiently large now gives arbitrary rational precision on $c$; §6 gives the uniform bound $V_d\le 23/12$ for choosing $d$.

## 6. Explicit bounds by potentials

We give both directions directly in the deterministic problem. Reciprocal component sizes were suggested as an upper-bound test after Corollary 5 in the 2008 draft. A quadratic correction is useful here.

For a differentiable function $F$ of $z$, let
$$
 \Delta_e=-\nabla F\cdot v_e,\qquad
 \mathcal H_K(F)=\tfrac12\sum_eD_e(\Delta_e)_+^2 .
$$
For $\eta>0$ put $s=1-t+\eta$. Along a trajectory, the derivative of $F(z)/s$ plus the running cost equals
$$
 \frac{F(z)}{s^2}+
  \sum_eD_e\left(\frac{a_e^2}{2}-\frac{\Delta_e}{s}a_e\right)
 \ \ge\ \frac{F(z)-\mathcal H_K(F)}{s^2}.
 \tag{8}
$$
Equality holds when $a_e=(\Delta_e)_+/s$, if within the allowed range. Thus:

* If $F\le2\sum_i z_i$ and $\mathcal H_K(F)\le F+5/K$, choose $\eta=2/\lambda$. The terminal penalty dominates $F(z(1))/\eta$, so $V_d\ge F(\mathbf e_1)/(1+\eta)-5/(K\eta)$.
* If $F\ge K^{-1}\sum_i z_i$, $\mathcal H_K(F)\ge F$ and $\Delta_e\le4$, choose $\eta=1/(\lambda K)$. The equality controls are admissible, and are Lipschitz feedback for the potentials below. The terminal penalty is now at most $F(z(1))/\eta$, so $V_d\le F(\mathbf e_1)/(1+\eta)$.

In both cases send $d\to\infty$ after applying the test.

Let $I,J,L$ be independent with probabilities $p_i$ (including $\infty$), and set $x_i=1/i$, $h_{ij}=1/(i+j)$, with reciprocal infinity zero. Introduce
$$
 m=\mathbb E x_I^2=\sum_i z_i/i,\qquad
 q=\mathbb E h_{IJ}^2,\qquad
 d_{ij}=x_i+x_j-h_{ij}.
$$
We use $h_{ij}\le(x_i+x_j)/4$, $h_{ij}^2\le x_i x_j/4$ and the identity
$$
 d_{ij}^2=x_i^2+x_j^2+h_{ij}^2.
 \tag{9}
$$
For $0\le\gamma\le 1/2$ take
$$
 F_\gamma=2m-\gamma q,\qquad B_i=\mathbb E\frac{i}{(i+L)^2},\qquad
 R_{ij}=B_i+B_j-B_{i+j},
$$
where terms involving an infinite argument in $i/(i+L)^2$ are set to zero. For finite $i>K$, $B_i$ is still defined, with the same distribution of $L$. Since $0\le q\le m/4$ the size bounds in both tests hold. Differentiating in $z_i$ gives $g_i=2x_i-2\gamma B_i$ for the gradient, extended by the same formula to all sizes; indeed $q$ is a quadratic form in the small $z_i$ with no term involving $p_\infty$.

The untruncated drop $g_i+g_j-g_{i+j}=2(d_{ij}-\gamma R_{ij})$ is nonnegative, since $B_i\le x_i$. The actual drop for two small components overflowing $K$ adds $g_{i+j}\in[0,2/K]$, and other drops are unchanged. Both drops are at most $4$. With the convention of zero for the pair $(\infty,\infty)$ it follows that
$$
 H_\gamma:=\mathbb E(d_{IJ}-\gamma R_{IJ})^2
 \le \mathcal H_K(F_\gamma)\le H_\gamma+5/K .
 \tag{10}
$$
The factor is correct because summing $D_e$ over unordered types is half an independent ordered-pair average. The error bound follows by subtracting the squares of the two drops and dividing by four.

### Upper bound

For finite positive $i,j,k$, put
$$
 R_{ij;k}=\frac{i}{(i+k)^2}+\frac{j}{(j+k)^2}
                    -\frac{i+j}{(i+j+k)^2},\qquad
 G=\sum_{\rm cyc} h_{ij}^2,\qquad
 W=\sum_{\rm cyc}d_{ij}R_{ij;k}.
$$
Then $W\le 2G$. In fact, with $S=i+j+k$, $D=(i+j)(j+k)(k+i)$,
$$
 2G-W=\frac{P}{D^2 S},\qquad
 P=\sum_{\rm sym}i^3j^2 + 4ijk(i^2+j^2+k^2)+10ijk(ij+jk+ki),
 \tag{11}
$$
by clearing denominators; the symmetric sum has six terms. This remains an inequality with infinite sizes by continuity from finite arguments (each ratio with an infinite argument is interpreted by its limit). Averaging it gives $\mathbb E d_{IJ}R_{IJ}\le 2q$. For $\gamma=1/3$, (9) yields
$$
 H_\gamma\ge 2m+q-4\gamma q=F_\gamma.
$$
Thus the upper test gives $c\le F_{1/3}(\mathbf e_1)=23/12$.

### Lower bound

For $\gamma=457/1000$, the following elementary polynomial inequality holds:
$$
 2\gamma W-(1+\gamma)G-\gamma^2\sum_{\rm cyc}R_{ij;k}^2\ge0.
 \tag{12}
$$
For completeness, here is a finite integer-coefficient proof, also implemented in the accompanying [checker](check.py). By symmetry put $i=u,\ j=u+v,\ k=u+v+w$ with $u,v,w\ge0$. Multiply the left side by $10^6 D^4 S^4$. By (11) the polynomial to expand is
$$
 371000 \sum_{\rm cyc}\left(\frac{D^2S^2}{i+j}\right)^2
 -914000 P D^2 S^3
 -208849\sum_{\rm cyc}
   \left(i\left(\frac{DS}{i+k}\right)^2
       +j\left(\frac{DS}{j+k}\right)^2
       -(i+j)D^2\right)^2 .
 \tag{13}
$$
Every quotient shown cancels one factor of $D$. A short exact check is to initialize $D=(2u+v)(2u+2v+w)(2u+v+w)$ and $S=3u+2v+w$, use ordinary polynomial addition and convolution for (13), and inspect the coefficients $[u^a v^b w^{14-a-b}]$ for $0\le a\le14,\ 0\le b\le14-a$. Of these 120 coefficients, 117 are positive and three zero; the checker uses only integer arithmetic. This proves (12), extending again by limits. Jensen's inequality conditional on $I,J$ gives $\mathbb E R_{IJ}^2\le \mathbb E R_{IJ;L}^2$. Consequently averaging (12) proves
$$
 2\gamma\mathbb E d_{IJ}R_{IJ}\ \ge\
 (1+\gamma)q+\gamma^2\mathbb E R_{IJ}^2.
$$
By (9)–(10) the lower test now applies, giving $c\ge F_\gamma(\mathbf e_1)=2-\gamma/4=7543/4000$.

**A calculation-free alternative for a slightly weaker lower bound.** Take $F=2m-\beta r^2$ where $r=\mathbb E x_I=\sum_i z_i$, $\beta=1-\sqrt3/2$. For pairs of small sizes not overflowing the drop is $2(d_{ij}-\beta r)$, and for a small size paired with infinity it is the same expression. Overflow adds $2/(i+j)-2\beta r\le2/K$. The positive-part square, averaged with the factor $1/4$, is therefore at most $\mathbb E(d_{IJ}-\beta r)^2+5/K$, even including the extra nonnegative square for $(\infty,\infty)$. Since $\mathbb E d_{IJ}\ge 3r/2$ and $q\le r^2/4$, this expectation is at most $2m+(1/4-3\beta+\beta^2)r^2=F$. The lower test alone gives $c\ge 1+\sqrt3/2$.


The [starting-forest extension](PROFILES.md) also proves the starting-profile claim in §2.3 of the 2008 draft.

## December 15 companion

[Finite N Rate](FINITE-N-RATE.md)

Adds a uniform $O(n^{-1/9})$ error to the limiting unrestricted optimum evaluated at the empirical starting-forest profile, for uniform single-offer, exponential single-offer and Poisson offers. The exponent is not claimed optimal. The earlier qualitative initial-profile convergence is not a new result here. This does not compare the performance of one online policy across models.
