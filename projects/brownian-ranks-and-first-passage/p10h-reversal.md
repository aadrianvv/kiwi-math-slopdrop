# Hitting a reversed order and its neighborhoods

Use [the inversion model](p10g-inversions.md), with $M=\binom N2$. Write $V_N(m)$ for the number of permutations with at most $m$ inversions. For every integer sequence $0\le m=o(N)$ we obtain
$$
 \boxed{\displaystyle
 b_{M-m}(N)\sim \frac{K(1)}{4}\,N^4\,\frac{V_N(m)}{N!}.}
$$
In particular this gives the coefficient for reaching the fully reversed order, the exterior Weyl chamber problem of [Ben-Naim (2010), p. 7, (30)](https://arxiv.org/pdf/1010.2563#page=7). The coefficient uses the **same** $K(1)$ as in [the orthant estimate](p10d-orthant-hitting.md). The [surface estimate](supporting/inversions/separate.md) gives $K(1)\ge1/(\pi^2/2+\pi)>2/e^3$. Thus the coefficient $1/(2e^3)$ in the displayed estimate (30) is too small. The [exactly matched circular cone](supporting/inversions/cone.md) gives a still smaller order, by a factor growing linearly in $N$.

The distance between two orders is the number of pairs ordered differently. A hit means that the order enters the ball of radius $m$ about the reversal. Ties need not be included in the sets of attained orders below. In stationary Brownian windows, distinct simultaneous ties are polar, deterministic endpoints have no ties and every tie in the interior is approached by both relative orders almost surely.

## 1. Counting orders on a short window

Work with independent stationary standard Ornstein–Uhlenbeck coordinates of correlation $e^{-|s|/2}$. Let $B_N(L)$ be the number of distinct strict orders observed during $[0,L/N^4]$. For every fixed $L>0$,
$$
             \mathbf E B_N(L)\longrightarrow H(L/4),                 \tag{1}
$$
where $H$ is the orthant function at $h_0=1$ in [the short-window argument](p10d-orthant-hitting.md). The variables on the left are uniformly integrable.

Write the paths up to a common positive multiplier as $G_i+B_i(e^t-1)$, with independent standard normals and independent standard Brownian motions. Scale space by $N^2$ and use the Brownian clock $u=N^4(e^t-1)$. For every pair take the initial gap
$$
                x_{ij}=N^2|G_i-G_j|/\sqrt2
$$
and attach the subsequent Brownian difference divided by $\sqrt2$, oriented to start with the positive gap. In the scaled clock this mark is a standard Brownian motion. For gaps bounded by fixed $R$, the marked point process converges to a Poisson cloud of intensity $\frac12\sqrt{2/\pi}\,dx$ on $[0,R]$ with independent Brownian marks. Indeed, the one-pair density is $\sqrt{2/\pi}\exp(-x^2/(2N^4))/N^2$, and the $\binom N2$ pairs give the stated intensity. In any fixed factorial moment the disjoint pairs factor exactly. A diagram of distinct pairs using $v$ vertices in $j$ connected components contributes $O_R(N^{2j-v})$ by exposing a spanning tree per component, each new vertex costing $O_R(N^{-2})$ by bounded Gaussian density. Thus all overlaps vanish. This proves Poisson convergence by factorial moments. With probability tending to one the selected pairs are disjoint, and then their marks conditional on the initial positions have exactly the independent laws claimed.

The expected number of pairs starting above $R$ and reaching equality is bounded by $C\int_R^\infty e^{-c x^2/L}\,dx$ for large $N$. Thus, to arbitrarily small error in probability, the number of orders is just the number of distinct sign patterns visited by paths of the restricted cloud. For clarity, the count and starting gaps for disjoint pairs converge even in total variation at fixed $R$. Inclusion-exclusion for exactly $k$ points uses the factorial measures with the remaining coordinates integrated out, divided by $k!$ and the factorial of the number of extra points. Truncating at a fixed order bounds the error by the first omitted integral by Bonferroni. At every fixed order the disjoint densities converge in $L^1$, overlaps have vanishing total mass, and the limiting Poisson remainder tends to zero as the truncation increases. The counts are tight. The small change of terminal clock from $L$ to $N^4(e^{L/N^4}-1)$ has vanishing effect by continuity and absence of an endpoint tie.

For an orthant window of duration $s/N^2$, the expected number of distinct sign patterns is $2^N$ times the probability of visiting any specified orthant, by reflection symmetry. Scaling its starting absolute positions by $N$ gives exactly the same cloud limit with twice the intensity, since the starts have the half-normal density. That limit in expectation is $H(s)$ by the cited proof. Indeed the sign counts are uniformly integrable as they are bounded by $2^Z$ where $Z$ is the binomial count of coordinates hitting zero, with bounded mean. Halving the intensity amounts to doubling all gaps, hence dividing the clock by four by Brownian scaling. This identifies the limiting expectation in (1) once uniform integrability for orders is proved.

## 2. A forest estimate

Draw an edge for every pair meeting in the window. An order is encoded by its inversion vector relative to the starting order. The entry for an index counts earlier indices now to its right. Thus $B_N(L)$ is at most the product over indices of one plus the number of incident edges to earlier indices. Expanding, each monomial chooses at most one edge towards earlier indices at each vertex. It is a forest, since the last vertex on an undirected cycle would have to select two. Each undirected forest occurs at most once.

Let $Y_i$ be one plus the absolute maximum displacement of the scaled Brownian noise for coordinate $i$ through time $2L$. These independent variables have uniformly finite exponential moments of every fixed order. Every edge requires $|G_i-G_j|\le(Y_i+Y_j)/N^2$. Thus conditional on these noises a particular tree on $s$ given vertices has probability at most
$$
     (C/N^2)^{s-1}\prod_i Y_i^{\deg(i)}
$$
by exposing from a root and using $Y_i+Y_j\le2Y_iY_j$. By the Prüfer code, summing the products over trees gives $(\sum_i Y_i)^{s-2}\prod_i Y_i$ for $s\ge2$. Its expectation is at most $(s-2)!\,C_L^s$ using the exponential series. Summing also over the vertex sets gives a bound $C_L'{}^s N^{2-s}$ on the expected count of trees of size $s$. Disjoint vertex sets are independent. Hence the expected number of all forests containing at least one tree of size at least three, ignoring isolated vertices, is $O_L(N^{-1})$. Indeed sum the products of the tree bounds over ordered lists, dropping disjointness in this sum of bounds, and divide by the factorial of the list length. Mark one large tree in the list and sum the remaining exponential series.

The contribution of forests made of disjoint edges is uniformly integrable. The expected count with $j$ edges is bounded by $C_L''{}^j/j!$ by the same reasoning. For each fixed $j$ the count has bounded second moment by the diagram bound $O_L(N^{2l-v})$ for the union of two matchings with $l$ components on $v$ vertices, proved using the same spanning-tree estimate. Truncating in $j$ proves the assertion and completes (1).

## 3. Small inversion balls

For orders at distance $d\ge1$ the overlap of their radius-$m$ balls is at most
$$
             V_N(m)\,\epsilon_N^d,\qquad \epsilon_N\to0.                \tag{2}
$$
Indeed use the first order as reference and choose a uniform permutation in its ball. Its inversion vector is uniform among vectors with entries in $[0,i-1]$ of sum at most $m$. Put $q=m/(N-m)$ for large $N$. The fraction with sum at most $m-j$ is at most $q^j$. For one step, any vector of sum at most $l-1$ can be incremented in at least $N-l$ positions, and any target of sum at most $l$ has at most $l$ predecessors. Iterate for $l\le m$, interpreting negative thresholds as empty. Also the probability that a prescribed list of $j$ distinct pairs is inverted is at most $q^j$, by subtracting the required counts from their corresponding vector entries.

If the sampled order has distance at most $m$ from the second order too, its unused budget plus twice the number of disagreements with the first among the $d$ changed pairs is at least $d$. Thus the unused budget is at least $d/2$ or at least $d/4$ of those pairs are inverted. A union bound gives (2) with $\epsilon_N=4q^{1/4}$, also valid for $m=0$.

By label symmetry we may sample the target order independently and uniformly. Conditional on the paths, a short-window hit then has probability given by the fraction of all orders in the union of balls about the attained orders. With $p_N=V_N(m)/N!$, (1), (2) and uniform integrability show that
$$
  \Pr(\text{hit in }[0,L/N^4])/p_N\to H(L/4).
$$
Indeed use two-term inclusion-exclusion when there are at most a fixed number of orders, then let that cutoff increase.

## 4. Separating the windows

Call a unit window in the scaled time $N^4t$ good if it observes at most $B$ distinct orders. For two good unit windows whose starts differ by $l\ge2$ in this clock, both within a fixed physical interval of length $T$, we have
$$
 \Pr(\text{both good and both hit})
        \le C_T B^2 p_N\exp(-c_T l^{1/4}).                         \tag{3}
$$
To prove it, divide the particles into independent groups of size
$$
             s=\max(2,\lceil N/l^{1/4}\rceil).
$$
There are at least $c_T l^{1/4}$ complete groups for large $N$. For all sufficiently large $l$ each group has probability bounded below by a positive constant depending on $T$ of forcing a disagreement between **every** order in one window and **every** order in the other.

In detail put $\Delta=l/N^4\le T$. At the first starting time a group contains a pair in $[-1,1]$ separated by between $\eta\sqrt\Delta$ and $2\eta\sqrt\Delta$ with probability bounded below, for fixed small $\eta>0$ depending on $T$. Indeed the expected count is comparable to $s^2\sqrt\Delta$, bounded above and below by positive constants, and overlapping pairs cost $O_T(s^3\Delta)$ in the second moment by conditioning on the common coordinate. Choose one such pair by a deterministic rule. Conditional on these starts, the Brownian representation of their difference gives probability bounded below of retaining the initial sign throughout the first window and the opposite throughout the second. After rescaling time by $\Delta$ in the Brownian clock and space by $\sqrt\Delta$, the first window lasts $O(1/l)$, the second starts in $[1,e^T]$ and lasts $O_T(1/l)$. A fixed positive-probability Brownian tube achieves these signs for every allowed initial separation. Bounded $l$ can be absorbed in the constant of (3).

If $J$ groups force a disagreement, any two orders from the respective windows have distance at least $J$. Average over the independent target, using (2) and the trivial bound for distance zero. On the good intersection this gives at most $B^2p_N \epsilon_N^J$ for large $N$, with $0^0=1$. Independence of the groups proves (3).

## 5. From a window to the exponent

Write $P_N(T)$ for the stationary hit probability. Cover by windows of scaled length $L$ for the upper bound. For the lower bound pack windows of positive integer length $L$ separated by gaps $g=\lceil\sqrt L\rceil$, keeping only hits in good unit subwindows. The loss per packed window is at most $Lp_N\eta(B)$ with $\eta(B)=\sup_N\mathbf E[B_N(1)\mathbf1_{\{B_N(1)>B\}}]\to0$ by §2. Sum (3) over constituent unit windows of any one packed window against all subsequent ones. Two-term inclusion-exclusion gives
$$
 \frac{H(L/4)-L\eta(B)-C_T B^2 L\sum_{l\ge g}e^{-c_T l^{1/4}}}{L+g}
 \le\liminf_N\frac{P_N(T)}{TN^4p_N}
 \le\limsup_N\frac{P_N(T)}{TN^4p_N}
 \le\frac{H(L/4)}{L}.
$$
Send $L\to\infty$ at fixed $B$, then $B\to\infty$. Both bounds tend to $K(1)/4$ by [the orthant limit](p10d-orthant-hitting.md#4-separating-windows). Since $V_N(m)\le\binom{N+m}m$ by inversion vectors, $N^4p_N\to0$. Apply [the transfer inequality (1)](p10g-inversions.md) and finally send $T$ to infinity. This proves the claimed equivalent.

For $m/N\to c>0$ finite, the [linear budget argument](supporting/inversions/linear.md) replaces $K(1)$ by $h^4K(h)$ with $h=1/(1+2c)$.
