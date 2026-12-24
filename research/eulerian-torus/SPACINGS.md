# The limiting macroscopic spacings of the Eulerian torus

**Proposed theorem.** For fixed dimension $d\ge3$ the large excursions of the uniform bidirected torus tour, divided by its total length, have the uniform-simplex spacing law, conditionally on their number. In fact their locations have a stronger description conditional on the limiting local routing. This concerns the distribution question in [Aldous and Yu (2014), pp. 1–3](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=2); the authors describe the analogy of uniform spacings for ordinary random walk, but their explicit Conjecture 0.1 asks for less, already treated in [PROOF.md](PROOF.md). No independence assumption on the microscopic excursion lengths is made or concluded here.

## 1. Statement and ingredients

Use $G=G_N$, $q=2d$, $n=N^d$, and total arc count $M=qn$, as in [PROOF.md](PROOF.md). Pair the incoming to outgoing arcs by independent uniform bijections at **all** vertices. Condition on a single cycle. This is a uniform cyclic Eulerian circuit since each such circuit gives exactly one routing. Give its arcs times in $\mathbb T=\mathbb R/\mathbb Z$ in that order with spacing $1/M$ and an independent uniform common rotation. Write $U_1,\dots,U_q$ for the times of the outgoing arcs at $o$, labeled by direction. A local limit of the routing means convergence of the bijections in every fixed neighborhood, forgetting times.

**Theorem.** The joint local routing and $q$ times converge in law. In the limiting routing on $\mathbb Z^d$, arcs are partitioned into doubly infinite paths by their successor relation. Conditional on this routing, assign each distinct path through the $q$ outgoing arcs an independent uniform circle point; give each of those arcs its path's point. This gives the limiting $q$ times.

The number of distinct points has the law $S$ of [PROOF.md](PROOF.md), described also in [COUNTS.md](COUNTS.md). Therefore, conditionally on $S=s$, the limit of the decreasing sequence of lengths divided by $M$ is the decreasing rearrangement of a $\mathrm{Dirichlet}(1,\dots,1)$ vector of dimension $s$, padded by zeros to $q$ entries (the vector $(1)$ if $s=1$). Here and below conditional descriptions of the limit include joint convergence with the big count for the cutoffs of [PROOF.md](PROOF.md).

We use the following inputs proved in the other files:

* the determinant calculation in §2 of [PROOF.md](PROOF.md), the tightness of returning paths in its §3, and its Fourier estimates in §4;
* absence of mesoscopic excursions at any fixed vertex, equivalently
$$
 \lim_{J\to\infty}\lim_{\delta\downarrow0}\limsup_{N\to\infty}
 \Pr(\text{an excursion there has length in }[J,\delta M])=0;     \tag{D1}
$$
indeed a violation would give divergent lower and sublinear upper cutoffs along a subsequence, contradicted by that result with a sufficiently slow common cutoff;
* the elementary exterior port conductance and cut argument of §2 of [COUNTS.md](COUNTS.md), recalled below.

Here is the strategy. We build finite marked switches supporting $m!$ equally weighted internal routings for arbitrarily large fixed $m$. Reordering three visits at such a switch acts as a random exchange of intervals of circuit time, preserving the law. The main issue is the distribution of the cuts themselves. A second-order determinant identity, with the microscopic part subtracted exactly, bounds a crossing functional of pairs of switch visits. An elementary concentration lemma then forces the empirical times in a typical switch to approach Lebesgue measure as $m\to\infty$. This permits exchanges at three independent uniform cuts, whose only stationary law on any fixed number of distinct labeled points is the independent uniform law.

## 2. Local mixing and ergodicity along a path

We justify first a uniform-time property of any fixed local mark in the tour. Write $\mathcal P$ for the limiting law of uncolored local routings (i.e. forgetting the times).

**Local law.** The limit exists, is mixing under translations, and is the same as the local limit in a cube with all exterior vertices identified to $\partial$, taking independent uniform bijections except at $\partial$ which is unpaired, conditional on no extra cycles.

Indeed, denote by $U$ the random arc successor matrix, setting rows at arrivals to an unpaired boundary to zero. Write $V=\mathbb E U$. For a prescription of the complete bijections at a fixed finite set of sites, let $V+\Delta$ be the corresponding conditional mean. As in the principal-minor argument for (1) of [PROOF.md](PROOF.md), in either case the expectation of $\det(1-zU)$ is the determinant using the corresponding mean: the fixed blocks need not be averaged. On the torus the coefficient of $1-z$ in $\det(1-zU)$ is $M$ on one cycle and zero otherwise. On the cube the value at one indicates no extra cycles. Thus the probability of the prescription under the desired conditioning, divided by its independent probability, equals
$$
 \lim_{z\uparrow1}\det(1-z\Delta(1-zV)^{-1}).                     \tag{D2}
$$
Only fixed rows are needed. On the torus
$$
 (1-zV)^{-1}_{ef}=\mathbf1_{e=f}
     +\frac zq(1-zP)^{-1}_{\mathrm{head}(e),\mathrm{tail}(f)}
$$
for the ordinary walk $P$, by the arc-to-vertex factorization. For interior entries the same formula holds in the cube with the walk killed at $\partial$. The torus pole $1/(n(1-z))$ in the walk resolvent disappears under $\Delta$, whose rows sum to zero. The remaining Green entries tend in both models to $g$ on $\mathbb Z^d$ by the Fourier and killed-walk limits in [PROOF.md](PROOF.md). This proves the asserted common limit. As $g(u,v)\to0$ with distance, the determinant for two prescribed sets far apart splits in the limit into their separate factors. This gives translation mixing. There are almost surely no finite cycles under $\mathcal P$, as is seen already on finite neighborhoods.

**Switching two different paths.** In $\mathcal P$ the switch interchanging the predecessors of two outgoing arcs at the same vertex preserves the restricted measure on the event that the arcs are on distinct doubly infinite paths. This follows by passing to the limit from the cube with $\partial$ unpaired. There it is a bijection on routings in which the arcs lie on different boundary-to-boundary paths. The event of being on the same path can be approximated in probability by testing connection in boundedly many steps: if one follows the other, the intervening section is a concatenation of at most $q$ returns to the vertex. Those lengths on returns avoiding $\partial$ are tight. In fact unpairing the vertex gives the two-boundary experiment of §3 of [PROOF.md](PROOF.md), tilted by the number of paths going from the vertex to $\partial$, as follows by the label-insertion calculation of §1 of [COUNTS.md](COUNTS.md) with the two boundaries interchanged. This tilt has bounded density uniformly in large cubes since the mean number of such paths tends to $q/g_0>0$. This proves the passage to the limit, first on cylinder tests. The same switch on distinct bi-infinite paths again gives two distinct bi-infinite paths.

**Path ergodicity.** Root $\mathcal P$ at a uniform one of the $q$ outgoing arcs at the origin. Let $T$ move to its successor, translating the new tail to the origin. This invertible transformation preserves probability by translation invariance and the bijections, or by the finite-torus limit. It is ergodic. To see this, let a bounded invariant function give a label to each arc by rerooting. Almost surely the label is constant along each path. Approximate the function in $L^1$ to within $\epsilon$ by a bounded function of a fixed neighborhood and the marked direction.

Take two outgoing arcs $e,f$ at the same site on distinct paths and switch their predecessors. The old label of $e$ equals its new label almost surely: compare the local approximations many steps forward, where the arcs agree and eventually their fixed neighborhoods avoid the switched site. The approximation errors integrated on the event are at most $q\epsilon$ on each side by stationarity for the uniform direction and the restricted switching invariance just proved. Each path eventually leaves each finite set in either time direction, since no arc repeats. Sending the steps to infinity and then $\epsilon$ to zero proves the equality. Comparing backwards in the same way shows the new label of $e$ equals the old label of $f$. Thus the label is common to all arcs at each vertex, hence common everywhere by connectivity. It is deterministic by translation ergodicity, proving the assertion.

**Time marginals.** Given a fixed local event $A$ and a fixed relative arc at each translate, the empirical time measure of that arc over translates satisfying $A$, divided by $n$, converges in probability to $\mathcal P(A)$ times Lebesgue measure. To prove this, take the empirical probability over all $M$ arcs of the rerooted local routing with marked direction and arc time. Every subsequential random limit has deterministic uncolored marginal equal to the rooted law just used. Indeed the expectations give that law, and each limiting marginal is $T$-invariant (the successor permutes the arcs), so extremality by ergodicity gives the assertion. Moreover the joint limit is invariant under $T$ on the first coordinate alone, since along a successor the time changes by $1/M$ on the circle. Its time marginal is Lebesgue. Disintegrating over time and applying the same extremality shows it is the product. These limits may be taken on compact spaces by periodically extending finite routings, and invariance is tested by continuous functions. Restricting the marked direction and translating the local event gives the claimed time marginals.

## 3. A two-cycle budget

Write $\mathbb P_0$ for independent pairings on the torus, $p_1$ for the probability of one cycle and $\mathbb P_1$ for the law conditioned on one cycle. Let
$$
 B_N(J)=\frac{\mathbb E_0[\mathbf1_{\{\text{two cycles, both lengths }>J\}}\,l_1 l_2]}{p_1 M^2},
$$
where $l_1,l_2$ are the two lengths when there are exactly two cycles. We will use
$$
 \lim_{J\to\infty}\limsup_N B_N(J)\le \tfrac12.                    \tag{D3}
$$
The subtraction of short cycles is important here.

First $\mathbb E_0\det(1-zU)=\det(1-zP)$ by the same minor calculation. On the left a cycle of length $l$ contributes a factor $1-z^l$. Comparing the coefficients of $(1-z)$ and $(1-z)^2$ at one, and using §4 of [PROOF.md](PROOF.md), gives
$$
 B_N(0)=\frac{M-1}{2M}+\frac1M\sum_{\lambda\ne1}\frac{\lambda}{1-\lambda}
 \longrightarrow \tfrac12+\frac{g_0-1}{q},                         \tag{D4}
$$
where $\lambda$ runs through the walk eigenvalues.

Root a cyclic trail $\beta$ of length at most $J$ by specifying its first arc leaving $o$. Here we **allow** repeated visits to $o$ and use no arc twice. Write $w_\beta=\prod_v(q)_{j_v}^{-1}$ including $o$, where $j_v$ counts departures, for its independent probability to occur as a cycle. For $M>2J$,
$$
 B_N(0)-B_N(J)=\frac1q
   \sum_{\beta:\,|\beta|\le J} (1-|\beta|/M)w_\beta
                 \frac{p_1(G-\beta)}{p_1(G)}.                     \tag{D5}
$$
In this formula the sum includes all choices of first arc at $o$, and $p_1(F)$ is the one-cycle probability for independent routings on $F$. Indeed the factor $l_{\rm short}$ counts all choices of the first arc, then translation invariance gives $n$ times the contribution at $o$. Given this cycle the residual pairings are independent uniform.

For fixed $\beta$ the ratio in (D5) tends to the same limit as
$$
 D_{G_R-\beta}(1)/D_{G_R}(1)
$$
in the cube with only $\partial$ absorbing, with $D$ as in §2 of [PROOF.md](PROOF.md). Here is a verification. On the torus leave a distant untouched vertex $u$ unpaired. The probability of no extra cycles with this boundary is $q$ times the probability of a single cycle after pairing there, since one cyclic permutation is required on the $q$ returning paths. Thus the ratio is given by the finite-row walk determinant (4) of [PROOF.md](PROOF.md) grounded at $u$. The argument also applies to disconnected residuals, with zero numerator if an extra nonisolated component remains. At any isolated vertex in the residual, replace the zero walk row by a transition to a fixed nearby nonisolated vertex outside the changed set and distinct from $u$. This does not change the determinant since the isolated column is still zero in the walk matrix. Hence the change in the transition matrix has zero row sums, and fixed support independent of the distant $u$. In the torus limit the killed Green kernel on this support is
$g(v,w)-g(v,u)-g(u,w)+g_0$
by §6 of [PROOF.md](PROOF.md). Now let $u$ go to infinity; the left-hand ratio was independent of $u$. The constant $g_0$ disappears under the row-sum-zero change, leaving just $g$, as for the exterior-absorbed determinant limit. This proves the ratio claim.

It remains to sum the limiting rooted-cycle masses. In the cube the sum over **all** such rooted cycles avoiding $\partial$, weighted by $w_\beta D_{G_R-\beta}(1)/D_{G_R}(1)$, equals $g_{0,R}-1$, and its length tail is tight as $R$ grows. Here $g_{0,R}$ is the return Green entry at $o$ killed at $\partial$. To see this, leave both $o,\partial$ unpaired, condition on no extra cycles, and write $H$ for the number of paths from $o$ to $\partial$. Restoring the independent pairings at $o$, the chance of still having no extra cycles given $H$ is $H/q$, with mean $1/g_{0,R}$ as in §3 of [PROOF.md](PROOF.md). To form exactly one extra cycle rooted at a departure of $o$ using $k$ returning paths in specified order, prescribe their cyclic connections, and require no extra cycle from the remaining pairings. Summing over the ordered lists gives the expected number of such rooted cycles, on the event that there is just one extra cycle,
$$
 \frac{(q-H)_k}{(q)_k}\frac{H}{q-k},\qquad 1\le k\le q-H,
$$
conditionally on the two-boundary routing. When $H=0$ only $k=q$ contributes and the value is one. Otherwise the sum telescopes to $1-H/q$, by differencing the successive falling-factorial ratios. This calculation counts the first arc of the cycle as part of its specification. Dividing the expectation by $1/g_{0,R}$ gives the stated mass, exactly as obtained by prescribing each rooted cycle and requiring no extra cycle in its residual. Tightness follows since at most $q$ returning paths are concatenated and those are tight by §3 of [PROOF.md](PROOF.md), with bounded total conditional weight. Thus the sum of the fixed-cycle limits is $g_0-1$. Equations (D4)–(D5) prove (D3).

## 4. Finite switches of arbitrarily large order

Fix $m\ge3$, independent of $N$. A switch is a finite set $D$ of directed lattice arcs, with $m$ designated input arcs $a_i$ and $m$ output arcs $b_j$. We prescribe successor connections **within** $D$, leaving the predecessors of $a_i$ and successors of $b_j$ free. There are $m!$ allowed prescriptions, one for each permutation $\pi$: they partition $D$ into $m$ paths from $a_i$ to $b_{\pi(i)}$. Each prescription uses precisely the same sets of incoming and outgoing slots at every vertex. Any prescription can therefore be replaced by any other, leaving all other connections unchanged. We need these additional properties:

1. No two arcs of $D$ are reversals of one another. The inputs start at distinct sites $s_i$, and outputs end at distinct $t_j$, all $2m$ sites distinct. The $t_j$ admit disjoint parallel rays to infinity avoiding $D$.
2. In every prescription any two paths through the switch share an internal vertex visited exactly once by each, and by no other switch path.

Here are explicit construction details. In three coordinates use $m$ lanes parallel to the first axis with second coordinates spaced by three and third coordinate zero. A stage brings two adjacent lanes through one vertex where the continuations can be interchanged. For example, after translating so the two second coordinates are $0,3$, start the lanes at $(0,0,0),(0,3,0)$, and run both straight along the second axis to $c=(0,1,0)$. From $c$ the two routes are
$$
 \begin{split}
 &(1,1,0),(1,0,0),(2,0,0),\\
 &(0,1,1),(0,2,1),(0,3,1),(1,3,1),(1,3,0),(2,3,0).
 \end{split}
$$
Other lanes go straight. Separate the stages by straight pieces and put straight pieces at both ends. First use fixed adjacent exchanges reversing the order by crossing each pair once. Then use a fixed sequence of adjacent stages allowing every permutation by suitable choices, for example repetitions of a left-to-right bubble sort pass, which can sort any initial order (or use the reversed sorting network). For each desired permutation choose just one implementation. The first reversal supplies property 2, and no edge is used in both directions.

At any translate $x$, call this switch **marked** if its inner connections form one of the prescriptions, and every outside segment from an output until the next input, excluding the switch arcs themselves, has length greater than $J$. This is a fixed local event for fixed $m,J$. It is unchanged at $x$ by changing the prescription there, even when the change splits the circuit. In a one-cycle routing, any outside segment can be lengthened by $O_m(1)$ arcs to a return trail at a vertex in the switch. Indeed the switch paths immediately before and after the segment are distinct, since their cyclic order is a single $m$-cycle. Travel from a shared vertex on the first to that vertex on the second. There may be other visits to this vertex in the outside segment, but this trail is a concatenation of at most $q$ true excursions there. In particular a segment of length between $J$ and $\delta M$ implies a true excursion of length between $J/q$ and $\delta M+O_m(1)$ at one of a fixed finite set of sites.

**Positive density uniformly in $J$.** Write $p_{m,J}$ for the probability of a mark in $\mathcal P$. We claim $\inf_J p_{m,J}>0$ for fixed $m$. Use the cube model of §2 with only the exterior vertex $\partial$ unpaired. Fix an inner cube $B$ large enough to contain $D$. Pair only the sites outside $B$ other than $\partial$, conditioning on no cycles there. The exposed paths connect the ports of $B$ to each other and to $\partial$. The number of outward ports with an exposed path to $\partial$ exceeds any fixed constant with probability bounded below if $B$ is chosen sufficiently large, uniformly as the surrounding cube grows. Indeed its mean equals the effective conductance from $B$ to $\partial$, arbitrarily large as proved in §2 of [COUNTS.md](COUNTS.md), and the number of ports is fixed once $B$ is chosen.

We describe a completion of positive probability forcing a mark for every fixed $J$ as the surrounding cube grows. Put $b=m+|D|$ and choose the side radius of $B$ larger than $2b$ and sufficiently large for the preceding event with threshold $q(2b)^d+m$. Remove $D$, keeping the $m$ open slots at $s_i$ as sinks and the $m$ at $t_j$ as sources. Connect these sources via arc-disjoint paths in $B$ to distinct outward ports leading to $\partial$. For the cut check, take any set $A\subset B$ containing $k>0$ of the sources. If fewer than $k$ remaining arcs leave it inside the cube, the original number of undirected crossing edges there was less than $b$. Mark in each coordinate the values taken by their endpoints (fewer than $2b$ values). The hyperplanes of unmarked values form a connected union, without any crossing edge within that union. At least one of the $k$ outward source rays reaches the boundary without leaving $A$, since they are disjoint and avoid $D$. Thus $A$ meets and contains this union. Its complement has at most $(2b)^d$ vertices, so at least $m$ eligible outward ports lie in $A$. This proves the integral max-flow assertion.

Continue those paths to $\partial$, and pair remaining slots arbitrarily in $B$. All other noncyclic paths of this cut network start at $\partial$, including those ending in the $m$ sinks. Any leftover cycle touches $B$; it can be spliced into a path at a common vertex there, preserving the two endpoints, by exchanging successors. At sources and sinks the free connections to the open slots may also be used. Repeating eliminates all cycles: the undirected graph in $B$ after removing $D$ is connected since reverse arcs were not removed, so if cycles remain some cycle must meet a path in $B$. Restore $D$ with any allowed prescription. This is a routing with no extra cycles; following an output will reach $\partial$ before any next input. For a sufficiently large surrounding cube this forces the local test of length $>J$. The prescribed interior completion has probability at least $(q!)^{-|B|}$ given the exterior. Conditioning further on no extra cycles can only increase the unconditional probability of the joint success event, which already implies this condition. Passing to the local limit proves the claim.

## 5. The crossing inequality

In a one-cycle routing let $A$ be the set of marked translates, and $u_{x,j}$ the time at output $b_j$ of switch $x$. Put
$$
 \lambda_N=\frac1{|A|}\sum_{x\in A}\delta_{(u_{x,1},\dots,u_{x,m})},
 \qquad
 p_N=\frac1{|A|m(m-1)}
       \sum_{x\in A}\sum_{j\ne k}\delta_{(u_{x,j},u_{x,k})}.
$$
Use an arbitrary convention when $A$ is empty, an event of vanishing probability by §2 since $|A|/n\to p_{m,J}>0$ in probability. In particular all subsequential random limits of these measures have uniform individual time marginals, by §2. Here $p_N$ is the ordered distinct-index pair marginal of $\lambda_N$, not the one-cycle probability $p_1$.

For a circle interval $I$ set $d_I=|I|(1-|I|)$ with Lebesgue length $|I|$. For $u\ne v$ let $I(u,v)=[u,v)$ in positive order. We prove that in every iterated subsequential limit $N\to\infty$, then $J\to\infty$, at fixed $m$, the limiting random $\lambda,p$ satisfy:
$$
 \begin{split}
 &\lambda\text{ is carried by tuples with distinct entries a.s.},\\
 &\mathbb E\int \frac{d_I}{p(I\times I^c)}\,p(du,dv)\le 1,
       \qquad I=I(u,v).                                          \tag{D6}
 \end{split}
$$
Zero denominator at distinct endpoints means infinite cost. The first assertion follows from (D1): a close pair forces an outside segment of length at most $\delta M$ between consecutive visits to the switch, possibly by enlarging $\delta$ arbitrarily slightly for endpoint conventions. It also exceeds $J$. Apply §4's return-trail observation and sum the probabilities at the finitely many possible vertices of a single switch. Division by the limiting density of marks costs a bounded factor for fixed $m$, uniformly in $J$. The resulting bound vanishes as $J\to\infty$ and $\delta\downarrow0$, so no mass at coincident times survives. More explicitly, for each positive target error choose $J_0$ large and $\delta>0$ small using (D1), then the same bound works for all fixed $J\ge J_0$ in the $N$ limit.

For the inequality consider each $x\in A$ and each unordered pair of output labels $\{j,k\}$. Replace the prescription $\pi$ by $(j\, k)\pi$ using the fixed table of §4. This splits the tour into two cycles with lengths $l_1,l_2>J$. Conversely on any two-cycle routing $\omega'$ let
$$
 R(\omega')=\sum_{y\text{ marked in }\omega'} k_y(m-k_y)
$$
where $k_y$ counts the outputs on one of the cycles at $y$. This counts exactly the marked switches and unordered pairs whose interchange merges the cycles. Indeed contracting the inner paths makes the operation a transposition at the specified outputs; the mark at the chosen site is unchanged. The individual operation is involutive even though marks at other sites might change. All unconditioned routings have equal mass. Therefore
$$
 \mathbb E_1\sum_{x\in A,\ j<k}
         \frac{l_1 l_2}{M^2 R(\omega')}\ \le B_N(J),              \tag{D7}
$$
where the summand uses the corresponding split routing.

For $I=I(u_{x,j},u_{x,k})$ the two cycles contain, outside the modified switch, the two arcs of circuit time $I,I^c$ respectively. Thus $l_1l_2/M^2=d_I+O_m(1/M)$, and
$$
 R(\omega')=|A|m(m-1)\,p_N(I\times I^c)+O_{m,J}(1).
$$
Indeed the number of unordered pairs across the indicated cut in any one mark is precisely the number of ordered pairs with the first point inside and the second outside. The change of a fixed finite wiring affects only boundedly many marks for fixed $m,J$, by locality, and boundedly many translates have outputs on the modified arcs. This proves the formula uniformly. Symmetry permits summing over ordered pairs with a factor $1/2$.

For precision in passing to limits, add $\eta>0$ to the normalized crossing denominator and replace the numerator by $(d_I-\eta)_+$. On $|A|\ge n p_{m,J}/2$ this only decreases the resulting bound for all sufficiently large $N$. The integrals of these bounded quotients under $p_N$ pass to the limit: if measures converge weakly to one with uniform marginals, interval-rectangle masses converge for moving distinct endpoints by the null boundaries, and the cutoff numerator vanishes near coincident endpoints. Equivalently use weak convergence on the compact space of probability measures, with the functional continuous at such limits. This works first as $N\to\infty$ and then as $J\to\infty$. Equations (D7) and (D3) give at most one after restoring the factor two. Sending $\eta\downarrow0$ proves (D6).

## 6. Concentration from crossing cost

We give the deterministic measure argument needed to exploit (D6). For any law $\lambda$ on distinct $m$-tuples with uniform marginals, let $\nu=m^{-1}\sum_j\delta_{u_j}$ for a tuple sampled from $\lambda$, let $\mathcal L$ be its law, and let $p$ denote the pair marginal sampled at distinct uniformly ordered indices. Write $Q=\int \nu\otimes\nu\,d\mathcal L$. Then
$$
 Q=\frac{m-1}{m}p+\frac1m\operatorname{diag}(\mathrm{Leb}),\qquad
 p(I\times I^c)=\frac{m}{m-1}\big(d_I-V(I)\big),
 \qquad V(I)=\int(\nu(I)-|I|)^2\,d\mathcal L .
$$
In particular (D6), using $1/(1-a)\ge1+a$, implies
$$
 \mathbb E\,\mathcal D\le\frac1{m-1},\qquad
 \mathcal D=\int \frac{V(I(u,v))}{d_{I(u,v)}}\,p(du,dv).          \tag{D8}
$$

**Lemma.** For every deterministic sequence of these laws with $m\to\infty$ and $\mathcal D\to0$, $\mathcal L$ converges to point mass at Lebesgue measure.

The delicate point is to preclude chords whose endpoints coalesce. We give details. Write $\ell=|I(u,v)|$ and for an integer $K\ge5$ put $\delta=8\cdot 2^{-K}$. Since $Q(I\times I)=\ell^2+V(I)$,
$$
 \int_{0<\ell<\delta}\frac{Q(I\times I)}{\ell}\,p(du,dv)
       \le \delta+\mathcal D=:\epsilon .                         \tag{D9}
$$
We prove that the $p$-mass on this range is at most $C\epsilon^{1/8}$ for $\epsilon\le1$.

Bin the positively oriented chords into scales $k\ge K$ by $4h\le\ell<8h$ with $h=2^{-k}$. Denote the density of their initial points at scale $k$ by $g_k$ (without renormalizing), and set $G_k=\sum_{j\ge k}g_j\le1$ since the first marginal is uniform. Fix any translated nested dyadic grid on the circle and write $E_k$ for averaging over its intervals of length $h$. For a chord of scale $k$ starting at $u$ in a grid cell $P$ of length $h$, and a set $A\subset P\cap I$, let $W$ consist of $P$ and the next eight cells. Then
$$
 Q(A\times W)\ge \tfrac12\int_A G_k,\qquad
 Q(A\times W)^2\le Q(A\times A)\,Q(W\times W)
              \le 9h\,Q(I\times I).
$$
The first inequality counts starts of chords at that scale or finer; the second is Cauchy–Schwarz for the mixture defining $Q$. Consequently $Q(I\times I)/\ell\ge c(h^{-1}\int_A G_k)^2$ for an absolute $c>0$.

Use first the portion of $P$ from $u$ to its right endpoint as $A$, and bound $G_k$ below by $g_k$. On integrating against $g_k(u)$, the integral of the squared remaining mass in the cell equals one third of the cubed cell mass. Summing and applying (D9) gives
$$
 \sum_{k\ge K}\int (E_k g_k)^3\le C\epsilon,\qquad
 \sum_{k\ge K}\|E_k g_k\|_2^2\le C\sqrt{\epsilon},                \tag{D10}
$$
the latter by Cauchy–Schwarz and $\sum_k\int g_k\le1$.

Next let $b_k$ equal $g_k$ on the left child of each cell $P$ and zero on the right. For starts in the left child take the entire right child as $A$. If $R_k$ denotes the average of $G_k$ over that right child, extended constantly on the parent cell, then
$$
 \sum_k\int(E_k b_k) R_k^2\le C\epsilon,\qquad
 \sum_k\int(E_k b_k) R_k\le C\sqrt\epsilon .
$$
Also
$$
 \sum_k\|R_k-E_kG_k\|_2^2
  =\sum_k\big(\|E_{k+1}G_k\|_2^2-\|E_kG_k\|_2^2\big)\le3 .
$$
Indeed the differences of the two child averages from the parent average have equal magnitude. In the last sum replace $G_k$ in each positive term by $G_{k+1}$ at cost at most $2\int g_k$, then telescope, first for finite partial sums. Hence by (D10)
$$
 \sum_k\int(E_k b_k)(E_k G_k)\le C\epsilon^{1/4}.
$$
But $G_k\ge\sum_{j\ge k}b_j$ and the grid is nested. This same sum is at least
$$
 \sum_{j\ge k\ge K}\int (E_k b_k)(E_j b_j)
   \ \ge\ \tfrac12\left(\sum_k\int b_k\right)^2 .
$$
All estimates hold for every grid translation. Averaging the resulting bound on $\sum_k\int b_k$ over translations retains half of $\sum_k\int g_k$, proving the desired small-chord bound.

Now along any subsequence with $\mathcal L\Rightarrow\mathcal L_*$, the measures $p$ and $Q$ tend to the same limit $Q_*=\int\nu\otimes\nu\,d\mathcal L_*$. The small-chord bound, symmetry of $p$, and absence of exact ties before the limit imply $Q_*$ gives zero mass to the diagonal. Thus $\mathcal L_*$-almost every measure is atomless. Since $\mathcal D\to0$, dropping the denominator and passing to the limit yields
$$
 \iint\!\int \big(\nu'(I(u,v))-|I(u,v)|\big)^2\,
                  \nu(du)\nu(dv)\,d\mathcal L_*(\nu)\,d\mathcal L_*(\nu')=0.
$$
This passage follows by weak convergence of $p\otimes\mathcal L$ and continuity at distinct endpoints for atomless $\nu'$. For almost every such $\nu'$, the centered cumulative function $F_{\nu'}(t)=\nu'([0,t))-t$ is continuous on the circle, and the integrand inside the $\nu$ integral is $(F_{\nu'}(v)-F_{\nu'}(u))^2$. Its integral against $\nu\otimes\nu$ is continuous in $\nu$, so it vanishes on the entire support of $\mathcal L_*$, in particular at $\nu=\nu'$ for almost every $\nu'$. Hence $F_{\nu'}$ is constant on the support of $\nu'$. There is no complementary open gap, because $F_{\nu'}$ would decrease by its positive length between its endpoints. Thus $\nu'$ is Lebesgue measure, proving the lemma.

Returning to the random $\lambda$ of (D6), (D8) and the deterministic lemma show that the empirical measure of a sampled marked tuple tends in probability to Lebesgue as $m\to\infty$. For example, for any fixed metric on the compact space of circle probability measures inducing weak convergence, the conditional expected bounded distance to Lebesgue must tend to zero in probability: otherwise one can select a deterministic violating subsequence with $\mathcal D\to0$. In particular a uniformly ordered triple of different outputs has asymptotically three independent uniform times, even jointly with any other bounded random data held fixed when choosing the mark and triple. Precisely, conditionally on the empirical tuple law and the other data, choose a tuple from that law and then three different indices. The resulting conditional law converges weakly in probability to the fixed product law, since sampling with replacement differs in probability by at most $3/m$.

## 7. Reordering at a mark

Take any subsequential limit $X$ of the local routing at the origin together with its $q$ visit times. We show that its law is invariant under the following operation, leaving the local routing unchanged. Choose three independent uniform points on the circle, independent of $X$, the first distinguished. Cut at the three points, keep the interval starting at the distinguished point fixed, and exchange the other two intervals by translations, with no reversals. Apply this same interval exchange to the $q$ visit times.

For fixed $m,J$ weight the finite one-cycle law by $|A|/\mathbb E_1|A|$, and choose a uniform marked translate and a uniform ordered triple of distinct outputs there. This weighting goes to one in $L^1$ by §2. The joint law now gives equal mass to each admissible routing, mark and ordered triple. For the chosen switch the outside segments connect each output to one input, bijectively. The prescription determines their cyclic order. Cut at the three selected outputs and change that order by the indicated exchange of its three consecutive blocks, keeping the distinguished output at the same circle time. There is a unique new allowed prescription: choose the permutation from input to output that realizes the new cyclic order of the outside segments. This is an involution on the marked objects. The chosen switch still passes its test, and there is still one cycle. Other marks need not be preserved. Keeping the specified output at its old time preserves the uniform common rotation.

Outside the chosen finite switch the effect on times is the stated exchange up to $O_m(1/M)$, except possibly for times within $O_m(1/M)$ of the cuts. Indeed the outside segments themselves are unchanged and the total number of inner arcs is fixed. The probability that the chosen switch meets any prescribed finite neighborhood of $o$ tends to zero by translation symmetry. Thus the uncolored local routing at the origin is unchanged in the limit.

To detail the order of limits, first take $N\to\infty$ along the subsequence defining $X$, extracting joint limits with the empirical marked tuple law for fixed $m,J$ by compactness. The selected triple is sampled conditionally from this empirical law as in §6, a weakly continuous operation on the tuple law. Then take a further limit $J\to\infty$ for each $m$, so that (D6) holds, and finally $m\to\infty$. At this last limit the triple is independent uniform even jointly with $X$, by §6. Thus almost surely there are no ties among the cuts or with any of the original visit times. On the open set of such configurations the exchange is continuous. Consequently the finite involution gives the claimed invariance of $X$. Equivalently all these passages can use continuous tests vanishing in a small neighborhood of the tie set, then remove that neighborhood at the final limit, where it has arbitrarily small probability.

## 8. Uniqueness under three cuts and completion

A related two-point continuous interval-exchange mixing argument appears in [Foris, Maga and Sipos (9 December 2026), §4.2](https://arxiv.org/abs/2612.14615v1). Their cuts are external to the chain; they do not address the torus switch construction or the all-label conditional conclusion here.

For $s\ge1$, on the space of $s$ labeled **distinct** circle points the three-cut kernel has unique stationary probability equal to product Lebesgue measure. Here are details. Product Lebesgue is invariant, since every exchange preserves Lebesgue. For any configuration one can translate a single point by any sufficiently small positive or negative amount, leaving the others fixed, with a density bounded below on that small interval of translations. Indeed isolate this point in a small interval and swap that interval with an adjacent empty interval of the desired length on the right or left. The endpoint separating the two intervals and the opposite end of the occupied interval can range over fixed open intervals while the length of the empty one varies; the third, fixed piece of the circle starts at the distinguished cut. This gives the asserted density directly from the uniform cuts, with uniformly positive bounds for nearby configurations. Repeating for each label, the $s$-step kernel dominates a positive multiple of Lebesgue on a neighborhood of the initial configuration, locally uniformly.

Any stationary law is therefore absolutely continuous. Indeed the absolutely continuous part stays absolutely continuous, while any nonzero singular part would send a positive amount to an absolutely continuous measure in $s$ steps, contradicting stationarity. Let $f$ be the density. In a stationary chain for product Lebesgue measure, $f$ of the next state equals the conditional expectation of $f$ of the current state given that next state, by stationarity of the law with density $f$. Jensen with the strictly convex function $t^2/(1+t)$ for $t\ge0$ forces equality of the two density values almost surely. The same holds for $s$ steps, so by the local domination $f$ is almost everywhere constant locally, and hence on each connected component (one cyclic order). Swapping adjacent intervals each containing just one of two neighboring points has positive probability, and connects those orders by adjacent exchanges. The constants therefore all agree. This proves uniqueness.

Apply §7 conditionally on the limiting uncolored routing and the tie partition of the $q$ labeled times. These are unchanged by the interval exchange, whose cuts are independent of all original data. The preceding uniqueness gives independent uniform points on the distinct classes. To identify the partition, two arcs on the same limiting path have equal times, since they are connected in finitely many steps. Conversely if their times coincide, some direction around the tour between them has vanishing normalized duration. Such a section is a concatenation of at most $q$ excursions. By (D1), with probability tending to one in the successive cutoff limits, any such short section has bounded length and so gives a finite connection in the limiting routing. More explicitly, for fixed $J,\delta$, a pair at circular distance less than $\delta$ with no connection within $qJ$ steps in either direction requires a length in $[J,\delta M]$. The distance condition is open and the bounded-step test is local, so (D1) rules out a tie without any finite connection. This proves the asserted identification and removes the need for subsequence choices.

Finally, circular spacings with zeros for repetitions give the ranked normalized lengths. The big count converges jointly to the number of positive limiting spacings: (D1) excludes excursions above the big cutoff but below any sufficiently small fixed fraction of $M$ in the successive limits, and the big cutoff itself divided by $M$ tends to zero. The spacings of $s$ independent uniform circle points, started at one labeled point, have the stated uniform-simplex law by ordinary uniform order statistics. This completes the proof.

For example, conditional on four positive limiting spacings, the largest exceeds $1/2$ with probability $1/2$ and has mean $25/48$. Each individual spacing exceeds $x$ with probability $(1-x)^3$; more generally the intersection of any $j$ such events has probability $(1-jx)_+^3$ by translating and scaling the uniform simplex. Inclusion–exclusion gives both values without needing the probability of four excursions.
