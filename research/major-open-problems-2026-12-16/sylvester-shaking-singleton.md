# Arbitrary endpoint degrees: a full comparison when one hinge list has size one

Use the notation of the [free-target note](sylvester-shaking-free-targets.md) and the orientation expansion of the [forest note](sylvester-shaking-forest.md).

**Theorem.** For any size, all endpoint powers $a,b\ge0$, and arbitrary nonempty lists of interior labels $P,Q$ with repetitions allowed and $|P|+|Q|+a+b=m$, the shaking coefficient inequality
\[
                       D(P,Q,a,b)\ge D(PQ,\varnothing,a,b)
\]
holds when $\min(|P|,|Q|)=1$. This does not address both lists of size at least two with both endpoint powers positive.

## 1. Reduce to a difference of endpoint insertions

By symmetry take $Q$ a singleton of $d$-value $e>0$. Fix any matching of disjoint consecutive pairs from an orientation of the forest expansion. Uniformly choose one admissible red/blue target coloring by one fair bit per free site and one fair bit per pair (which member is red). Complementing all bits exchanges colors.

Order real sites by increasing $d_i=x_i/(R-x_i)$. Dispatch the list $P$ on red targets first, as in §1 of the free-target note, with Doob-transformed walks. We may fix their trajectories through absorption: each trajectory is nearest-neighbor and, in increasing $d$-order, visits a suffix of the sites. It ends on the right, and visits every site between any two sites it visits. Only the colors remain random. On successful assignments let $U,V$ be the surviving red and blue sites. Here $V$ consists of **all** originally blue sites.

Write $w_j(S)$ for the product of the $j$ largest $d$-values in $S$, zero if there are too few, $w_0=1$, $\phi(S)=\sum_j w_j(S)t^j$, and $W(S,T)=\phi(S)\phi(T)$. The extra target denoted by $e$ below is a new labeled copy even when its value is already present. By the singleton identity of the free-target note,
\[
 et\big(\phi(U)T_{1/e}\phi(V)-T_{1/e}\phi(U)\phi(V)\big)
      = W(U+e,V)-W(U,V+e).                                         \tag{1}
\]
Indeed $et T_{1/e}\phi(U)=(1+et)\phi(U)-\phi(U+e)$ by dispatching the right endpoint marks first and substituting $\min(e,u_{j+1})w_j(U)$ for the coefficient at $t^{j+1}$, with $u_{j+1}$ the next largest value or zero. Hence we need the averaged right-hand side of (1) at degree $k=b+1$ to be nonnegative, with failures of $P$ counted as zero.

## 2. Expand the endpoint weights by nested thresholds

Use as thresholds the distinct positive values among all $d_i,e$, in increasing order; each has as gap its difference from its predecessor, using predecessor zero at the first one. Expand each factor $d$ in a largest-product term into the sum of all gaps with threshold $\le d$. Fix a multiset of $k$ threshold labels, written $h_1\ge\dots\ge h_k$. We can treat the gaps as formal independent variables because the ordering determining every prefix is fixed.

Given two target lists $S,T$, write $S_h=\#\{s\in S:d_s\ge h\}$, and similarly for $T$. The given gap-monomial coefficient in $[t^k]W(S,T)$, multiplied by the product of the threshold-multiplicity factorials, is
\[
 \sum_{j=0}^k\ \prod_{\ell=1}^k
  \big[\min(j,S_{h_\ell})+\min(k-j,T_{h_\ell})-\ell+1\big]_+ .       \tag{2}
\]
For each $j$ take the top $j$ slots in $S$ and top $k-j$ in $T$. Assign the indexed thresholds in decreasing order to the chosen slots: the previously used $\ell-1$ slots all qualify for the next one. If one prefix is too short the final factor vanishes. This proves (2), including ties.

Expand the product by summing indicators that each eligible slot count is at least $m_\ell$, for arbitrary integers $\ell\le m_\ell\le k$. For fixed choices write $m_h$ for the largest such integer at each threshold that occurs. Also append $h=+\infty$ with $m_\infty=0$. Define
\[
                         g(S)=\max_h(m_h-S_h)\ge0 .
\]
Then the total contribution of these choices to (2) is
\[
 \mathbf 1\{S_h+T_h\ge m_h\text{ for all }h\}\,
                 \big(k+1-g(S)-g(T)\big).                           \tag{3}
\]
In fact the constraints are precisely the given total inequalities and $g(T)\le j\le k-g(S)$: expand the two minima as the minimum of four sums. When the total inequalities hold the interval is nonempty. If $g(S),g(T)$ attain their maxima at $h,h'$ respectively and $h\ge h'$, then $S_h+T_{h'}\ge m_h$, so $g(S)+g(T)\le m_{h'}\le k$; the reverse order is identical.

Say that $S$ **spans** $e$ if $g(S+e)=g(S)$, equivalently some maximizing threshold is $>e$. Otherwise adding $e$ reduces $g$ by exactly one. Spanning is upward closed: increasing the set by a value $c$ lowers all deficits for $h\le c$ by one. If a previously maximizing $h>e$ is lowered, then every threshold $\le e$ was lowered too.

For $S,T$ the two augmented target lists in (1), the indicator of total feasibility in (3) is the same in both cases. The difference of (3) is thus
\[
     \mathbf 1\{(U+V+e)_h\ge m_h\text{ for all }h\}
     \big(\mathbf 1\{V\text{ spans }e\}-\mathbf 1\{U\text{ spans }e\}\big).
                                                                        \tag{4}
\]

## 3. Surviving red slots under a right shift

For a fixed list of trajectories, deleting red slots that were never claimed does not affect the choices. If extra red slots are added, the set of red survivors only grows: at each step the enlarged set gives either the same first available slot or a slot outside the smaller set. In particular success persists.

A second fact is that replacing one available red slot $x$ by a larger $y$ not previously available preserves success, and the final red survivor set either stays unchanged or differs by one shift to a larger slot. To see it, couple the two dispatches. At a stage where the available sets are $H+x,H+y$, the new trajectory can always succeed if the old one did since the visited set is a suffix. If the common choice is the same site, the shift persists. If the respective choices are $x,y$, the sets coincide after the step. If they are $x,s$ for $s\in H$, then $s<y$: otherwise a path reaching $s$ before $y$ must start to the right of $y$, so it would reach $y$ on its way to $x$ before $s$, a contradiction. Equivalently a nearest-neighbor path cannot first visit $x,s$ both before an intervening $y$. The surviving shift is $s\to y$. If the choices are $s,y$, then $s>x$ by the same intervening-site observation, and the surviving shift is $x\to s$. Two different common choices are impossible since the order of common sites is fixed. This proves the fact by induction.

In particular, when $x$ was originally **unclaimed**, and $x,y$ are consecutive sites, the final shift replaces $x$ by a site $\ge y$, since $x$ cannot now survive and there is no intervening site.

## 4. Disjoint witnesses

For the fixed thresholds and integers from §2 let $A$ be the event on the coloring cube that $P$ succeeds and $(U+V+e)_h\ge m_h$ for all $h$. Let $B$ be the event that the **initial** red slots span $e$. Its bitwise complement $\overline B=\{\omega:1-\omega\in B\}$ says that $V$ spans $e$.

We show
\[
        \{A\text{ and }U\text{ spans }e\}\ \subseteq\ A\square B.    \tag{5}
\]
At a coloring on the left choose $\alpha>e$ attaining $g(U)$. Let $C$ be all surviving red slots strictly below $\alpha$. These witness $B$: removing the $U_\alpha$ higher slots increases every deficiency by at most $U_\alpha$ and the deficiency at $\alpha$ by exactly this amount, so $C$ still spans $e$. Fixing the bits of $C$ therefore guarantees $B$.

We verify that fixing **all other bits** guarantees $A$. Flip any selection of the bits of $C$. An unpaired flip removes an unclaimed red slot, making it blue. A paired flip removes an unclaimed red slot $x$ and makes its blue mate $y$ red. Only one possible flipped pair crosses the threshold $\alpha$ since these are disjoint consecutive pairs. If there is a crossing, $x<\alpha\le y$.

Delete all flipped red slots other than that possible crossing $x$ from the red roster, leaving the original execution unchanged. In the crossing case now shift $x$ to $y$. By §3 this preserves success, with one new red survivor at or above $y$ replacing $x$. Finally add all newly red slots below $\alpha$; this only enlarges the surviving red set. All originally surviving red sites remain available in the total residual set: those flipped are blue, the others survive as red. For $h\ge\alpha$ all original residual counts are maintained or increased: even if $y$ is no longer available as blue, the new red survivor at or above $y$ makes up for it. For $h<\alpha$ the new total count is at least
\[
                       U_h+V_\alpha\ \ge\ m_h .
\]
Indeed $V_\alpha\ge m_\alpha-U_\alpha=g(U)$ by the original feasibility and $\alpha>e$. These $V_\alpha$ slots can be counted separately from the original survivors $U$, since if a replacement was needed the new red survivor was not in $U$. This argument includes $\alpha=+\infty$ with $V_\alpha=0$. Thus $A$ is guaranteed, proving (5).

By [Reimer's finite-cube inequality](https://doi.org/10.1017/S0963548399004113), in the arbitrary-event formulation of [van den Berg–Jonasson, Proposition 1.3](https://arxiv.org/pdf/1105.3862#page=5),
\[
             |A\square B|\le |A\cap\overline B|.
\]
Together with (5) this gives nonnegative total (4) over the coloring cube. Sum over the integers and threshold labels in §2, restore the actual positive gap values, undo (1), average over trajectories and then over the forest orientations with their nonnegative weights. This proves the theorem.
