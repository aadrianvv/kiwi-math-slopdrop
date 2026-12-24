# A lower exponent for all bounded densities of finite variance

Suppose the iid increments have mean zero, variance one and a bounded density. For each fixed $\alpha>0$ we prove
$$
 \mathbf P\{L_n\ge\sqrt n(\log n)^{3/4-\alpha}\}\longrightarrow1.
$$
This gives the exact logarithmic exponent whenever the density has summable unit-interval suprema, by [the fine-bin upper bound](../../p5b-continuous-increments.md). The lattice setting is covered in §6. The [spread-out argument](spread.md) gives the matching upper exponent for every bounded density. We use [the forest construction](forest.md) and [the continuous lower bound](continuous.md).

## 1. Skeleton selections with fresh ancestors

Use the simple walk skeleton of [the continuous lower bound](continuous.md), with initial forest width $w$, $M\asymp(\log w/\log\log w)^{3/2}$ and deterministic horizon $N=\lceil Cw^2\rceil$. Put $K=\log w$ and $l=\log K$. All logarithmic estimates are for large $w$.

We refine the terminal spreading procedure so that every selected step has a fresh ancestor at every scale up to a polynomial in $K$. At the end of §4 of the forest construction, keep only terminal nodes of density at least $\delta M$ for small fixed $\delta>0$. Their expected sum of root counts is still $\gtrsim Mw$. In each retained node with $m'$ roots and width $a>1$, allocate $\lfloor m'/2\rfloor$ roots to the first half, continuing with the descendants at distance $a/2$ of the rest in the second half. Each child forest is fresh conditional on the splitting data, by the branching property. This is the deterministic version of the split in §2 there. Discard nodes whose density leaves $[\delta M/2,4M]$ and repeat until width one.

Indeed along a uniform independent spatial position in a retained node the successive densities stopped on first leaving this interval form a martingale. Their conditional squared increments are $O(M)$ since the offspring count after $a/2$ generations has variance $a$ per root and rounding changes either density by at most $2/a$. The chance of leaving is $O(K/M)=o(1)$ by the maximal inequality. Thus the expected number of selected roots at width one is still $\gtrsim Mw$. The number of selected up-steps per starting level is at most $4M$. As before, discard everything if the original excursions are not completed by time $N$, at arbitrarily small cost in the leading constant. The remaining selection uses only the first $N$ signs and independent auxiliary randomness.

Here and below, at any fixed width threshold $a_0\ge1$, stop each branch at the first node with width $a\le a_0$ before continuing its construction. The width is at least $a_0/K^2$ if $a_0\le w$, since each splitting factor is at most $2A\sqrt t\le K^2$. Within each such node that can contribute selections, there are at most $4Ma$ roots and their trees are fresh conditional on the splitting data so far. The horizon discard is imposed only after using freshness. In particular every disjoint family of nodes stopped this way has total width at most $w$.

## 2. A path estimate for the selected indices

Write $S_0,\ldots,S_N$ for the unscaled simple skeleton walk. For $1\le d$ and $1\le e\le d$, and an index $j<N$, consider earlier indices $0\le u<j$ such that
$$
 \operatorname{range}(S_u,\ldots,S_j)\le d,\qquad
 S_u-\min_{u\le v\le j} S_v\le e
 \quad\text{or}\quad
 \max_{u\le v\le j} S_v-S_u\le e ,
 \tag{2}
$$
where the range condition is required in both alternatives. We can retain a subset of our selected up-steps, still of expected cardinality $\gtrsim Mw$, such that the number in (2) is at most $C d e l$ at every retained starting index $j$, simultaneously for all $d,e$. We prove this below. It suffices to take dyadic $d,e\le 4N$ by rounding and truncation.

### Estimates on an ordinary walk

For a deterministic block of $s$ steps, count indices in (2) with the right endpoint fixed at its end, omitting the range condition. The count $R$ satisfies
$$
 \mathbf E\exp(cR/(e\sqrt{s}))\le C.
 \tag{3}
$$
Reverse the walk. We count visits within $e$ of its running minimum or maximum. From any state, the conditional probability of being within $e$ of the running minimum after $i$ additional steps is bounded by the probability of being within $e$ of the minimum over those new steps alone. The latter is $O(e/\sqrt i)$ by reversal, reflection and the binomial mass bound. Similarly for the maximum. Thus the expected remaining count at any time is $O(e\sqrt s)$. Applying Markov's inequality at successive stopping times of accumulating another $C'e\sqrt s$ visits gives (3). Also the probability that a simple walk stays within a range of $d$ for $L d^2$ steps is at most $C e^{-cL}$ by the Markov property on consecutive blocks of $d^2$ steps and a fixed chance of displacement greater than $d$ on blocks of $4d^2$ steps.

### Uniform estimate within a fresh node

Fix dyadic $d,e$. If $dK^6<w$, stop the construction as in §1 at threshold $a_0=dK^6$. Then $dK^4\le a\le dK^6$. In a fresh node we claim that, except with conditional probability at most $K^{-10}$, every consecutive segment of the traversal staying strictly inside its levels and of range at most $d$ has at most $C d e l$ indices within $e$ of a suffix extreme as in (2) with endpoint at the end of that segment.

To formalize the traversal, realize the fresh independent trees through their first $a$ generations by $m'$ independent positive excursions from zero. The relevant pieces are precisely contiguous pieces of the original walk that stay at heights $1,\ldots,a-1$ above the base of this forest. Extension of the trees past the top is irrelevant since a piece is stopped at the top. At interior levels the excursion steps are those of a simple walk until exit. The expected number of interior times is at most $2m'a\le 8Ma^2$, by criticality or by counting the two traversals of each edge in the first $a$ generations. Pieces at interior levels cannot run across different roots in the forest.

Use a nested grid of dyadic temporal blocks of lengths $s\le d^2$ with a common independent uniform integer offset modulo $d^2$. For any $s$, the expected number of eligible grid starts at interior times is at most $8Ma^2/s$. A bad event on a deterministic grid block conditional on being at an interior start, and requiring that block to remain interior, has probability at most the ordinary simple walk probability. We may sum these estimates by first conditioning on the grid and on the path through the grid start. Concatenation of excursions takes place only at height zero. No terminal selection has yet been conditioned upon.

* At scale $s=d^2$ there is, with error probability $\le K^{-12}$, no sequence of $L=\lceil C_1 l\rceil$ consecutive blocks staying interior with combined range at most $d$. This follows from the range estimate and $Ma^2/d^2\le K^{14}$, with $C_1$ sufficiently large.
* For every run of at most $L$ consecutive full blocks of length $d^2$ staying interior, the sum of their individual counts in (3) is at most $C_2 e d l$, except with probability $\le K^{-12}$. For a fixed start and length use (3) on independent ordinary walk blocks, giving tail $C^L\exp(-c C_2 l)$, then sum over expected eligible starts and lengths.
* For all smaller dyadic blocks of length $s=d^2 2^{-h}$ staying interior, the corresponding count is at most $C_3 e\sqrt{s}(l+h)$ except with total probability $\le K^{-12}$. Use (3) with the expected number of starts bounded by $8K^{14}2^h$ and sum in $h$.

Every segment staying interior of range at most $d$ is thus partitioned into fewer than $L$ full top blocks and at most two dyadic blocks of each smaller size. Its count is bounded by the sum of the individual counts, since shortening the suffix can only loosen the test. The series $\sum_{h\ge1}2^{-h/2}(l+h)$ is $O(l)$. This proves the claimed property, since a violation of the claimed property forces one of these exceptional events for every grid offset.

For this $d,e$, discard selections from any failed node and those with starting level at distance at most $d+1$ from a boundary of their node. The expected loss is $O(Mw(K^{-10}+K^{-4}))$ by the deterministic cap per level and the node widths. For a remaining index $j$, the whole backward segment ending at $j$ until the range first exceeds $d$ stays strictly inside this node. Indeed $j$ is an up-step within a rooted excursion of that node, and reaching its base or top would already exceed the range bound. Thus its count in (2) is bounded as desired.

When $dK^6\ge w$, apply the same grid proof directly to the simple walk of length $N$, with every grid start eligible and blocks required to fit the horizon. Here $N/d^2\ll K^{12}$, which suffices for all three estimates. Summing the losses over $O(K^2)$ dyadic pairs proves the assertion of §2.

## 3. Controlling long observation gaps

Take Brownian motion $B$, coarse crossing size $r=\sqrt M$, crossing times $\tau_j$ and skeleton $S_j=B(\tau_j)/r$ as in [the continuous proof](continuous.md). Embed the given law by the same two-sided exit scheme there. At each observation draw a fresh independent pair $(a,b)$ with law
$$
 \pi(da,db)=(a+b)\mu_+(da)\mu_-(db)/\mathbf E(X_1)_+
$$
and observe at exit from the relative interval $(-b,a)$. Bounded support is unnecessary. The gap conditional on the pair has mean $ab$, so the observation gaps have mean one. In particular
$$
 \int (1+a)(1+b)\,d\pi<\infty.                              \tag{4}
$$
Use the filtration revealing the pair only when it is needed.

Fix a retained index $j$ and its prescribed sign string through step $N$. We will bound the probability that the pair pending at $\tau_j$ has $\max(a,b)\le\epsilon r/4$, where $\epsilon$ is the small fixed constant used in the target argument. This bound is required conditionally on the signs, which determine our selections together with independent auxiliary randomness.

### Risk of a launch in a single crossing

Consider a crossing starting at $\tau_u$, $u<j$. At time zero condition immediately before the first pair is drawn. At any observation time in $[\tau_u,\tau_{u+1})$ we call drawing a new pair a launch. The initial state at $\tau_u$ may include an unfinished earlier gap. Translate to the interval $(-r,r)$. For any $s\ge1$, the expected number of launches at observations within distance $s$ of $r$ before this crossing ends is at most $Cs^2$, uniformly in the initial state, before conditioning on the crossing sign. Indeed at the first such observation there is a fixed chance to have exited by the next $\lceil C's^2\rceil$ observations, by the central limit theorem applied to the independent future increments, using their sum to move by more than $s$. Choose $C'$ large enough for uniformity over $s\ge1$. Repeat at the next visit after that block of observations if necessary, giving a geometric bound. The same holds near $-r$.

For a fixed launch position $y$ and pair $(a,b)$, the chance the gap remains pending through exit at $r$ is at most
$$
 \mathbf 1_{r-y\le a}\,\frac{b}{r-y+b}
$$
by the Brownian hitting probability, ignoring the other crossing endpoint. Sum over the launches, integrating over the fresh pair. For any prescribed measurable set $E$ of pairs, the probability of a launch in this crossing with pair in $E$ still pending at crossing exit is at most
$$
 C\int_E \min(1+a,r)\min(1+b,r)\,d\pi.                   \tag{5}
$$
Indeed for upper exit the strip $r-y\le1$ costs $O(1)$. For $s<r-y\le2s$, $s\ge1$ dyadic up to $\min(a,2r)$, the estimate is $O(s^2\min(1,b/s))$ per pair by the launch count. This geometric sum gives the integrand in (5), and the other exit is symmetric. The estimate holds given the past at the crossing start uniformly over the pending state, with a factor two if also conditioning on the next sign. Pairs are revealed at launch, so the launch count estimate may be applied before each fresh draw. Apart from time zero, coincidences of observation and skeleton times have probability zero since observation locations have densities and skeleton heights lie on a fixed lattice.

### Excluding just the dangerous launches

For a pair write
$$
 d=2+(a+b)/r,\qquad e=2+\min(a,b)/r .
$$
If a launch in crossing $u$ is still pending at $\tau_j$, its launch location lies within $r$ of $rS_u$, and all positions $rS_{u+1},\ldots,rS_j$ are within its barrier interval. Thus (2) holds for this $u,d,e$, using the smaller side to choose the suffix extreme. Let $E_u$ consist of pairs satisfying this necessary condition in the fixed sign string and $\max(a,b)>\epsilon r/4$. Forbid launches with these pairs in crossing $u$ that are still pending at the end of that crossing. This is an event tested entirely by $\tau_{u+1}$, with conditional probability at most
$$
 p_u=C\int_{E_u}\min(1+a,r)\min(1+b,r)\,d\pi
$$
by (5). This applies also under the fixed signs, since after the current crossing the remaining signs are independent of the history through its end. Each $p_u=o(1)$ by (4). By (2) and $de\min(1+a,r)\min(1+b,r)\le C(1+a)(1+b)$,
$$
 \sum_{u<j}p_u\le C l\int_{\max(a,b)>\epsilon r/4}(1+a)(1+b)\,d\pi=o(l).
$$
Successively conditioning at the crossing starts shows that the probability of avoiding all these events is at least $\prod_{u<j}(1-p_u)\ge\exp(-o(l))$. On avoidance, the pending pair at $\tau_j$ has both sides at most $\epsilon r/4$. If $j=0$ simply require the same for the first pair. All bounds are uniform over the retained indices and sign strings.

## 4. Hitting the assigned bin

Divide each target interval $jr+[\epsilon r,2\epsilon r]$ for a spatial level $j$ into $\lceil4M\rceil$ equal bins as in the continuous proof. At a retained crossing with a small pending pair the path until the next observation stays within distance $\epsilon r/2$ of its starting height. Thus the first observation lies strictly inside the crossing and the later observation gaps are fresh. The argument for a bin $J\subset[\epsilon r,2\epsilon r]$ of length comparable to $1/r$ in §3 there applies from this first point, since for $\epsilon^2r^2\le k\le2\epsilon^2r^2$ the required displacement is at most $3\sqrt k$.

For clarity, the path error estimate does not need bounded gaps. During the first half of $k$ new observations, the probability of Brownian displacement at least $r/4$ from its starting point is $O(k/r^2)$ by the stopped Brownian maximal inequality and the mean-one gaps. The independent remaining half supplies an endpoint density bound $C/\sqrt k$. If the exit occurs in the second half and the final point is in $J$, the Brownian path relative to the endpoint in that half moves distance at least $r/2$. This event is contained in the event of displacement at least $r/4$ from the beginning of that half, again of probability $O(k/r^2)$, with the first half supplying the density bound. Thus the same $O((k/r^2)|J|/\sqrt k)$ error holds. The local central limit theorem, second moment and upward sign arguments are unchanged. In particular, conditional on the signs, a retained crossing supplies its desired sample with probability at least $\exp(-o(l))$ by §3. Expected total score is at least $Mw\exp(-o(l))$, capped deterministically by $4Mw$.

## 5. Time truncation and amplification

Take $w$ as in §4 of the continuous proof, with small fixed $\eta>0$. The deterministic cap requires that the probability lost to time truncation be $o(\exp(-o(l)))$. The coarse time $\tau_N$ is a sum of $N$ independent exit times of mean $r^2$ and variance $O(r^4)$, so $\mathbf P(\tau_N>n/2)=O(1/N)$ by Chebyshev and the choice of $\eta$. For the observation times, $\mathbf P(T_{n-1}<n/2)$ is exponentially small by applying exponential Markov to the negative of the iid gaps of mean one. Thus the probability of a score $\ge Mw\exp(-o(l))$ remains at least $\exp(-o(l))$ after truncation. For any fixed $\alpha>0$, divide the walk into $\lceil(\log n)^\alpha\rceil$ independent increment blocks. Each succeeds with probability $(\log n)^{-o(1)}$, so some block succeeds with probability tending to one. Its score is at least $\sqrt n(\log n)^{3/4-\alpha}$ for large $n$, as claimed.

## 6. All finite-variance laws supported on a lattice through zero

For a centered nondegenerate law with support in a multiple of $\mathbb Z$, the same argument gives the lower exponent $3/2$ under weak increase. Rescale to integers of greatest common divisor one and discard zero increments as in [the finite-support argument](../../p5a-centered-walks.md). The observation gaps now have mean $\sigma^2$, the positive finite variance. Use the same law $\pi$ of exit pairs, now discrete, and take integer $r=\lfloor\sqrt l\rfloor$. The estimates of §§1–3 are unchanged, with the following convention about ties. If $\tau_u$ coincides with an observation time, the pair for the new launch is drawn after conditioning at $\tau_u$. Forbid launches still strictly pending at $\tau_{u+1}$ as in §3. Hence either $\tau_j$ itself is an observation or on the avoidance event there is a small pending pair. In particular launches in the past cannot affect a fresh pair drawn at $\tau_j$.

For every selected up-step starting at height $x$ target exactly $x$. If already observed at this start, use that observation. Otherwise the next observation before exit is $x+z$ with $|z|\le r/4$ on the small-pair event. There is a fixed finite subset of nonzero increments of positive probability with both signs and greatest common divisor one. Indeed successive greatest common divisors stabilize. Choose fixed words in this subset summing to $1$ and $-1$ by Bézout and addition of a strictly positive zero-sum relation, as in the finite-support argument. Repeating the appropriate word $|z|$ times reaches $x$, with all intermediate heights within $r/4+O(1)$ of $x$. At each step require a pair from this finite subset with the desired signed exit. This event has probability bounded below by a positive constant per step, and also bounds every between-observation displacement by a fixed constant. The whole path stays inside the crossing for large $r$. The probability cost is at worst $\exp(-O(r))=\exp(-o(l))$, and given this success the exit upwards still has probability $1/2$. Sample times are used only in the half-open crossing intervals, hence are distinct.

Take $w$ a power of two of size $c\sqrt n/\sqrt{\log\log n}$ up to rounding. The truncation in §5 with time threshold $\sigma^2 n/2$ applies unchanged. Thus probability at least $(\log n)^{-o(1)}$ suffices for length $\sqrt n(\log n)^{3/2-o(1)}$, with the same amplification.

For both exponents the amplified failure bound is summable along dyadic $n$, since it is at most $\exp(- (\log n)^{\alpha/2})$ for all large $n$. Monotonicity and a countable sequence $\alpha\downarrow0$ give the lower exponent almost surely. With only finite variance, the rate implicit in the $o(1)$ may depend on the tail in (4), and need not be a fixed power of $\log\log n$ in our argument.
