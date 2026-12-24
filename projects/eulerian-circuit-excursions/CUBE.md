# The shortest excursion of a uniform Eulerian circuit on the cube

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r425.md). This is not peer review or formal verification.

**Proposed proof.** [Aldous and Yu, *Random Eulerian Circuits*, p. 4, example (b)](https://www.stat.berkeley.edu/~aldous/Papers/aldous_eulerian.pdf#page=4) single out the shortest excursion on the Hamming cube. Their paper dates the original problem to a 1996 conversation and the website in 2003; the explicit example is in the 2014 paper. This is distinct from their Conjecture 0.1 about fixed-dimensional tori, which we do not address. [Ferudun's 2026 preprint](https://eulersolve.org/papers/amr-096-0015/) treats example (a), the complete graph, via BEST and first-excursion hazards.

## 1. Statement

Let $n=2^d$. Replace each edge of the $d$-cube by both directed arcs. Take a uniform Eulerian circuit, presented as a walk $X_0,\ldots,X_{dn}$ starting from the origin $o$. There are $d$ excursions from $o$, of lengths $L_1,\ldots,L_d$ in temporal order. Rotating a cyclic circuit to a uniformly selected occurrence of $o$ gives this rooted law; the lengths as a multiset need no choice of rotation.

**Theorem.** As $d\to\infty$, the number of excursions of length two converges to $\mathrm{Poisson}(1)$. Jointly and independently in the limit, the rescaled lengths $dL_i/n$ of the remaining excursions have the bounded-window counts of a rate-one Poisson process on $[0,\infty)$. More precisely, the counts in any fixed collection of disjoint bounded intervals $(a,b]$, $0\le a<b$, converge jointly to independent Poisson variables of means $b-a$, together with the independent length-two count. In particular, with $L_{\min}=\min_i L_i$,
$$
 \Pr(L_{\min}=2)\longrightarrow 1-e^{-1},
 \qquad
 \Pr(dL_{\min}/n>x\mid L_{\min}>2)\longrightarrow e^{-x}
 \quad(x\ge0).
$$

The estimate behind the proof is local in time. In a window of order $d\log d$ a typical bridge of a walk on the **frozen residual graph** has few collisions. A comparison of last-exit tree probabilities then transfers a sharp, pointwise mixing estimate through the actual depletion of arcs. We use a stop to ensure the geometry needed by the comparison; that stop is negligible over the much longer window needed to find short excursions.

## 2. Exploration and a stopping rule

For a prefix of the circuit ending at $x$, the residual graph is obtained by removing its traversed arcs. Write $D_v$ for the remaining outdegree at $v$. The remaining trail must end at $o$. In a residual graph with all degrees positive and a connected bidirected spanning subgraph the following version of BEST applies. Choose a uniform directed spanning tree toward $o$. Reserve the tree arc at each nonroot vertex for its last departure and independently shuffle the other outgoing arcs uniformly, including all departures at $o$. Follow these orders from $x$. This samples a uniform completion. Indeed last exits must point toward $o$ along a tree; conversely the walk can stop only at $o$ by the degree imbalances, and if unused arcs remain then they are balanced, forcing unused last exits all the way to $o$, impossible. The numbers of orderings per tree are the same. This also proves the representation at time zero.

Set $M=\lfloor100d/\log d\rfloor$ (all estimates are for sufficiently large $d$). Call a cube edge good if neither direction has been used. For a cube edge in direction $i$, its $d-1$ parallel neighbors are its translates by each of the other coordinate vectors. A prefix is **regular** if:

* no vertex has made more than $M$ departures;
* for each edge at most $d/8$ of its parallel neighbors are not good.

It is **strongly regular** if these caps are replaced by $\lfloor M/2\rfloor$ and $d/16$. Let $\tau$ be the first nonregular time. These conditions are hereditary to shorter prefixes.

At a regular prefix each vertex has lost at most $2M+1$ incident good edges (arrivals and departures differ by at most one). Any cube edge $uv$ in direction $i$ has at least $d/2$ available detours $u,u+e_j,v+e_j,v$ using only good edges: exclude the bad parallel neighbors and bad edges at $u,v$. Here addition is modulo two. This implies connectivity and the following uniform comparison for real functions $g$ on vertices:
$$
 \sum_{\text{cube edges }uv}(g(u)-g(v))^2
 \le C\sum_{\text{good edges }uv}(g(u)-g(v))^2.                 \tag{1}
$$
Indeed average over the detours and apply Cauchy–Schwarz along each. A fixed good edge occurs in at most $O(d)$ such detours (in each two-coordinate square containing it there are only three other edges).

## 3. A frozen walk and the tree correction

At a regular prefix balance the residual graph as follows. If $x=o$ add nothing. Otherwise add an artificial arc $o\to x$ for opposite parities, or two artificial arcs $o\to z\to x$ through any opposite-parity vertex $z$ for equal parities. Keep parallel arcs distinct. On this frozen graph let $P$ choose a uniform outgoing arc and let $\widetilde D_v$ be the outdegree. The graph is Eulerian and bipartite. Its invariant probability $\pi$ is proportional to $\widetilde D_v$, and $P^*$, its stationary reverse, chooses a uniform reversed arc. We have $\pi_v\asymp1/n$, and each parity has mass $1/2$.

### Mixing

There are absolute constants $c,C>0$ such that, for a sufficiently large fixed $K$, all $t\ge Kd\log d$ and parity-compatible $v,w$,
$$
 \left|\frac{P^t(v,w)}{2\pi_w}-1\right|\le C d e^{-ct/d}.        \tag{2}
$$
We give details to account for the directed deletions. For a probability measure $\mu$ write $\operatorname{Ent}_\mu(h)=\mathbb E_\mu[h\log h]-(\mathbb E_\mu h)\log(\mathbb E_\mu h)$ for $h\ge0$, with $0\log0=0$. Let $A,B$ be the parity classes, with $\pi_A,\pi_B$ the conditional laws. For $f$ on $B$,
$$
 \operatorname{Ent}_{\pi_B}(f^2)\le
 C d\left(\|f\|_{2,\pi_B}^2-\|Pf\|_{2,\pi_A}^2\right).          \tag{3}
$$
Extend $f$ to $g$ by $Pf$ on $A$. The left side is at most a constant times $\operatorname{Ent}_{U}(g^2)$ for $U$ uniform on the whole cube: use the bounded conditional density ratio, the variational formula
$\operatorname{Ent}_\mu(h)=\inf_{a>0}\mathbb E_\mu[h\log(h/a)-h+a]$
with nonnegative integrand, and entropy decomposition by parity. By product tensorization of entropy,
$\operatorname{Ent}_{U}(g^2)\le(2/n)\sum_{uv}(g(u)-g(v))^2$.
Indeed the conditional two-point entropy of $g^2$ is at most its two-point variance divided by its mean, hence at most the squared difference (zero if identically zero); tensorization follows by decomposition one coordinate at a time and convexity of entropy as a functional of its argument. Use (1) and then sum over all arcs from $A$ to $B$ in the frozen graph. The latter sum of squared differences is
$\sum_{a\in A}\widetilde D_a[P(f^2)(a)-(Pf(a))^2]$,
equal to $\sum_{a\in A}\widetilde D_a$ times the norm difference in (3). This proves (3) and also its analogue for $P^*$.

For nonnegative $f$ with $\mathbb E_{\pi_B}f=1$, put $m=\mathbb E_{\pi_B} f^2$. Then $\operatorname{Ent}_{\pi_B}(f^2)\ge m\log m$ by Jensen applied to $\log(1/f)$ under the probability with density $f^2/m$. The next function $Pf$ again has mean one on its parity. Hence its log second moment is at most $(1-c/d)\log m$ by (3). Starting from a point density, the initial log second moment is $O(d)$; forward and backward densities therefore have squared distance from one at most $\exp(C d e^{-ct/d})-1$ after $t$ steps. Split the transition into two halves and apply Cauchy–Schwarz to these centered densities on the intermediate parity. This gives (2), adjusting constants. We choose $K$ large enough that the right side at $Kd\log d$ is at most $d^{-10}$.

### Short powers and the tree

For each $1\le j\le6$ the maximum entry of $P^j$ is $O(d^{-\lceil j/2\rceil})$. Indeed cube walks of fixed length $j$ between specified endpoints number $O_j(d^{\lfloor j/2\rfloor})$ by pairing coordinate flips except for the prescribed odd flips. Specifying the positions and identities of any artificial arcs breaks the walk into pieces with fixed endpoints and does not increase the order of this bound. Arc probabilities are $O(1/d)$. Also $P^2(v,w)=O(d^{-2})$ for $v\ne w$, by the bounded common-neighbor count, and all powers from six onward have entries $O(d^{-3})$ by stochasticity. The same estimates hold in reverse.

Write $\Pi(v,w)=\pi_w$, and let $J(v,w)=\sigma(v)\sigma(w)\pi_w$ with opposite signs $\sigma$ on the two parities. Then
$$
 Z=\tfrac12 J+\sum_{t\ge0}(P^t-\Pi-(-1)^t J)
 \quad\text{satisfies}\quad (I-P)Z=I-\Pi,\qquad
 Z_{vw}=\mathbf1_{v=w}+O(1/d).
$$
For the last estimate use the short-power bounds up to $Kd\log d$ and sum (2) thereafter; the subtracted entries up to the cutoff total $O(d\log d/n)$. The expected visits to $w\ne o$ from $v$ before hitting $o$, counting time zero, are
$$
 \widetilde G_{vw}= Z_{vw}-Z_{ow}+(\pi_w/\pi_o)(Z_{oo}-Z_{vo}).
$$
The expression vanishes at $v=o$ and solves the first-step equations off $o$. Thus for $v,w\ne o$ it is $\mathbf1_{v=w}+\pi_w/\pi_o+O(1/d)$.

For the residual walk **without** artificial arcs killed at $o$, the same estimate holds for its matrix $G$ of expected visits. At most one nonroot row $z$ changed in the killed transition matrix, by $O(1/d)$ in $\ell^1$. The inverse identity $G=\widetilde G+\widetilde G\Delta G$ with $\Delta$ the unbalanced minus balanced killed kernel proves the assertion: the maximum entry of $G$ is at most $O(1)+O(1/d)\max G$, and then the difference is $O(1/d)$ entrywise.

For $x\ne o$, the probability that a residual tree toward $o$ uses arc $x\to y$ equals
$$
 \frac{G_{xx}-G_{yx}}{D_x},\qquad G_{ox}:=0.
$$
Indeed differentiate the directed matrix-tree determinant in that arc weight at one. The reduced outgoing Laplacian has inverse $G\,\operatorname{diag}(1/D_v)_{v\ne o}$. By BEST the next-arc probability is one minus this tree probability, divided by $D_x-1$. At $x=o$ it is simply $1/D_o$. We obtain uniformly for every available arc
$$
 \Pr(x\to y\mid\text{prefix})\le \frac{1+C/d^2}{D_x},\qquad
 \Pr(x\to y\mid\text{prefix})\ge
 \frac{1-C/d^2-(C/d)\mathbf1_{y=o}}{D_x}.                      \tag{4}
$$
In particular the larger error for an arc entering the root is needed on only a few steps of a typical short bridge.

## 4. Comparing a window with the frozen walk

Choose $H=3\lceil Kd\log d\rceil$. Given a prefix at time $s$ ending at $x$, freeze the residual graph and its artificial arcs **at the start** of the window. For any continuation of length $t\le H$ that remains regular and uses distinct residual arcs, compare its probability with the $P$-walk from $x$ using the specified arcs (not merely specified endpoints). Denote the ratio by $W$, taking $W=0$ on all other frozen paths. In particular $\mathbb E_P W$ is the probability of staying regular. Distinct-arc paths staying regular are extendible by the connectivity already proved.

For the list of $t+1$ visited vertices let $R$ be the number of appearances after the first of their respective vertices, and $N_v$ the number of departures at $v$ in the window. The upper estimate (4), used successively in the evolving graph, gives on admissible paths
$$
 \begin{aligned}
 \log W
 &\le Ct/d^2+\sum_v\sum_{j=0}^{N_v-1}
             \log\frac{\widetilde D_v}{D_v-j}\\
 &\le Ct/d^2+\frac C d\left(1+R+\sum_v\binom{N_v}2\right).
 \end{aligned}                                                   \tag{5}
$$
Here $D_v,\widetilde D_v$ are the initial degrees for the window; at most two vertices have $\widetilde D_v>D_v$, and their departures total at most $2+R$. All denominators are of order $d$. The sum of binomials is at most $R(R+1)/2$ and also at most $MR$, since $N_v\le M$ on these paths. The lower estimate (4), dropping all the favorable degree ratios, gives
$$
 \log W\ge -Ct/d^2-C(1+R)/d .                                   \tag{6}
$$

### Frozen collisions

In any unconditioned frozen trajectory of at most $H$ steps, or its reverse, a vertex reached two steps later has conditional probability at most
$$
 C/d+C(H+1)/d^2=O(\log d/d)
$$
of having appeared earlier. Indeed the immediately preceding vertex cannot be repeated in one step. For the earlier list known two steps before, use the diagonal and off-diagonal two-step bounds of §3. This also works for a concatenated list of two independent paths (one possibly reversed), allowing the first two vertices of the second list as exceptions. Splitting into even and odd steps and iterating the conditional bound, for every fixed $\theta>0$
$$
 \mathbb E\exp(\theta R)\le \exp(C_\theta\log^2 d).               \tag{7}
$$
For example each parity count has generating function bounded by that of a binomial with $O(H)$ trials and success probability $C\log d/d$, up to the bounded exceptions; use Cauchy–Schwarz to combine.

For the frozen bridge of length $H$ from $x$ to any parity-compatible $y$, (7) still holds. Split into three equal pieces. The first two pieces together have density at most two relative to unconditioned forward motion by (2), since the final third can be used for mixing. Similarly the last two have density at most two against reversed motion from $y$. The first and last together have density at most two against *independent* forward and reversed motion from the two ends: for intermediate endpoints $v,w$ the ratio is
$$
 \frac{P^{H/3}(v,w)\,\pi_y}{\pi_w P^H(x,y)}.
$$
In each pair of pieces the number of repeats depends only on the multiplicities, unaffected by reversing the last piece. The total $R$ is at most the sum of the repeat counts in the three pairs (each repeat has an earlier witness; common endpoints may be double-counted). Apply Hölder.

It follows from (5) and (7) that for every fixed $p>0$, in any unconditioned window of length at most $H$, or any bridge of length $H$,
$$
 \mathbb E_P W^p\le 1+O_p(d^{-1/2}).                             \tag{8}
$$
Indeed on $R\le d^{1/4}$ use the quadratic bound in (5). On the rest, $\log W\le O(1)+C R$ when $W>0$ by the $MR$ bound; a larger fixed exponential moment in (7) makes this contribution smaller than any inverse power of $d$.

### The bridge lower bound

At a strongly regular starting history the frozen bridge of length $H$ has $W>0$ and $R\le d^{1/4}$ with probability $1-O(d^{-1/2})$. Here are details of what can go wrong.

* The repeat-count bound follows from (7). On $R\le d^{1/4}$ the per-vertex cap is safe. To lose the parallel-neighbor cap some coordinate direction must have been used at least $d/16$ times. In unconditioned forward or reverse motion the probability of taking a genuine arc in any fixed direction at any step is conditionally at most $C/d$. Use the first and last two thirds and a binomial tail at $d/32$, then sum over the $d$ directions; the result is smaller than any inverse power.
* In unconditioned forward or reverse motion up to time $H$, expected visits to a fixed vertex are at most $1+O(1/d)$, by the short powers and the $O(d^{-3})$ bound thereafter. Hence using an artificial arc has probability $O(1/d)$, also for the bridge by the first and last two thirds.
* A repeated directed arc in one unconditioned path has probability $O((1+\log^4 d)/d)$. Indeed, given the past, the chance of using an earlier arc is at most $C/d$ times the previous departures at the current vertex. Summing those counts gives at most $R(R+1)/2$ and (7) gives $\mathbb E R^2=O(1+\log^4 d)$ by integrating the tail. This covers repeats within the first two or last two thirds of the bridge. For a repeat between the first and last thirds use their domination by independent paths. Expose the first, and write $a_v$ for its arrivals at $v$. At $v$ the reversed last path has probability at most $C a_v/d$ of using the reverse of an exposed arc. Its expected visits at $v$ are at most $\mathbf1_{v=y}+O(1/d)$. Thus the total probability is bounded by $C\mathbb E a_y/d+O(H/d^2)=O(\log d/d)$.

Now (6) gives $\mathbb E_P W\ge1-O(d^{-1/2})$ under the bridge, starting from a strongly regular history. Combining this with (2) and (8), for all regular histories and compatible $y$ we have
$$
 \Pr(X_{s+H}=y,\ \tau>s+H\mid\text{history})
 \le 2\pi_y(1+O(d^{-1/2})),                                    \tag{9}
$$
with the matching lower bound $2\pi_y(1-O(d^{-1/2}))$ from strongly regular histories.

We also record estimates starting at any vertex $x=X_s$. For every regular history,
$$
 \begin{split}
 &\Pr(X_{s+2}=x,\ \tau>s+2\mid\text{history})\le (1+o(1))/d,\\
 &\sum_{3\le t<H}\Pr(X_{s+t}=x,\ \tau>s+t\mid\text{history})
       = O(d^{-5/4}).                                             \tag{10}
 \end{split}
$$
For the first inequality use (4) for each of the at most $d$ reversals. From a strongly regular history there are at least $d-2M-1$ good incident edges and every immediate reversal on one of them stays regular, giving the matching lower bound. For the second, odd returns are impossible. Apply Hölder with (8) at $p=6$ to the frozen return probabilities $O(d^{-2})$ at time four and $O(d^{-3})$ from six onward, giving $O(d^{-5/3}+H d^{-5/2})=O(d^{-5/4})$.

## 5. The stop is negligible

Fix $A>0$. For every regular starting history, the probability of returning to its current vertex within the next $A n/d$ steps **before** the stop is at most $C_A/d$. Indeed, use (10) and bound each later return probability by $C/n$ by conditioning $H$ steps earlier and applying (9). We always take windows within the length of the circuit.

Starting from time zero, the probability that the history fails strong regularity at any time up to $A n/d$ is smaller than any inverse power of $d$. To see this, for a fixed vertex condition on its first visit while still regular, then iterate the preceding return bound at successive visits (only the remaining horizon is needed). A violation of the strong departure cap before or at the first violation of either strong condition requires at least $\lfloor M/2\rfloor$ such returns before the offending departure. The union bound is
$$
 n(C_A/d)^{\lfloor M/2\rfloor}=\exp\big((\log 2-50+o(1))d\big).
$$
For the other condition use the BEST construction at time zero. Conditional on the initial tree the first $\lfloor M/2\rfloor$ slots at distinct vertices have independent shuffles, omitting the reserved arc where applicable. For a fixed cube edge its parallel neighbors have disjoint endpoint pairs. The probability either orientation of such a neighbor occurs in the indicated slots is at most $2\lfloor M/2\rfloor/(d-1)$. Thus the probability that more than $d/16$ of these neighbors are spoiled is at most
$$
 2^d\big(2\lfloor M/2\rfloor/(d-1)\big)^{d/16}.
$$
This suffices even after summing over all cube edges. This use of the initial tree is only for a probability bound; the conditional law in (4) always conditions on the actual circuit prefix, **not** on the tree.

## 6. From returns to the shortest excursion

For any event $E$ determined by a prefix ending at $o$ at a stopping time $s$, assume on $E$ that $s$ and the following horizon $T=\lfloor b n/d\rfloor$, $b>0$ fixed, fit within $A n/d$. We claim
$$
 \begin{aligned}
 \Pr(E,\text{next excursion has length }2)
   &=(1+o(1))\Pr(E)/d+O(d^{-\infty}),\\
 \Pr(E,\text{next excursion has length }\le T)
   &=(1+b+o(1))\Pr(E)/d+O(d^{-\infty}),                         \tag{11}
 \end{aligned}
$$
where $O(d^{-\infty})$ denotes a quantity bounded by every fixed inverse power, and the estimates are uniform in the event. The first line follows from (10) and §5.

For the second, count subsequent visits to $o$ in the horizon, stopped strictly before $\tau$, taking zero if $s\ge\tau$. For times $t\ge H$ after $s$ of compatible parity, condition at $s+t-H$. On $E$ this is again a prefix at which $E$ is known. Apply (9) and $\pi_o=(1+o(1))/n$ uniformly at regular histories. Upper and lower bounds differ from $(2/n)\Pr(E)$ by $o(1)\Pr(E)/n+O(d^{-\infty})/n$, since the probability of any violation of strong regularity over the entire deterministic horizon is $O(d^{-\infty})$. Thus the contribution to the expectation with indicator of $E$ from $t\ge H$ is $(b+o(1))\Pr(E)/d+O(d^{-\infty})$. Short times give $(1+o(1))\Pr(E)/d+O(d^{-\infty})$ by (10). The expected number of visits in excess of one, with the same indicator, is $O(\Pr(E)/d^2)$ by iterating the uniform stopped return bound at the next two and later visits. Finally removing the stop for the event of at least one visit costs $O(d^{-\infty})$. This proves (11).

Reordering the $d$ excursions in any prescribed way is a bijection of the rooted circuits, so their lengths are exchangeable. For any fixed number $r$ of prescribed distinct indices assign to each either the class of length two (parameter 1) or the class
$$
 L_i>2,\qquad a<dL_i/n\le b
$$
(parameter $b-a$). Reorder these excursions first and apply (11) successively, choosing $A$ large enough for their total possible length. For a class starting at $a=0$ subtract the first line of (11); for $a>0$ subtract two copies of the second at the two endpoints. This gives the product of the parameters times $d^{-r}(1+o(1))$ for the joint probability. Multiplication by $(d)_r=d(d-1)\cdots(d-r+1)$ proves convergence of all mixed factorial moments of the class counts for disjoint classes to the independent Poisson values. The joint law follows by the method of moments, proving the theorem.
