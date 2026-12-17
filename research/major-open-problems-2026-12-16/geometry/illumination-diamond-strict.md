# Strictness in the half-cube diamond-edge criterion

This note uses the hypotheses and the response-string construction from the companion [*Antipodal illumination by a recursive diamond-pair test*](illumination-diamond-graph.md). Thus $K\subseteq[-1,1]^n$ is unconditional, contains the coordinate unit vectors and the half cube, and
$$
 c\ge0,\quad h_K(c)\le1,\quad \sum c_i=2
 \quad\Longrightarrow\quad
 \operatorname{supp}c\text{ contains an edge of }G,
 \tag{1}
$$
where $ij\in E(G)$ means $|x_i|+|x_j|\le1$ throughout $K$.

**Theorem.** For $n\ge3$, unless $G$ is a matching with possible isolated vertices and $K$ is the product of its coordinate diamonds and intervals, at most $2^{n-1}-1$ pairs of opposite directions illuminate $K$. In the exception $K$ is a parallelotope requiring $2^n$ directions. If $\Delta(G)\ge2$, at most $3\cdot2^{n-2}$ directions suffice, in opposite pairs.

Write $y$ for a response, so illumination means $x-ty\in\operatorname{int}K$ for some $t>0$. We first give the extra details needed for the higher-degree argument.

## 1. Residual strings and equality

On any specified residual vertex set $R$, apply the companion's rule on $G[R]$, using any deterministic choice of ordered edges based on previously removed vertices. Use its decreasing $\delta_r$ with the finite exclusions taken in the **original** $K$, now also allowing $1/2$ in every set $T_{r-1}$ of prescribed values. The empty residual uses one empty assignment. Stated briefly:

* At an edge $pq$, equal signs remove $p$ with magnitude $1-\delta_r$. Different signs remove both, with magnitudes $1+\delta_r/2$ on $p$, $1-\delta_r$ on $q$.
* Unprocessed terminal coordinates have magnitude one and form an independent set. For any $x\in K$, the companion chooses a sign string with $|2x_l-y_l|\le1$ on $R$, matching nonzero terminal coordinates in sign.
* In that choice, the equal-sign branch can arise only if $|x_p|\le\delta_r/2$ or both $|x_p|,|x_q|>\delta_r/2$. This follows directly from the three cases of the sign choice.

Suppose $|2x_l-y_l|\le1$ also on the coordinates outside $R$, and a supporting functional $v$ normalized by $h_K(v)=v\cdot x=1$ has $v\cdot y\le0$. Then $v$ also supports $x-y/2$ by the half-cube hypothesis. With $c=|v|$, $\sum c_l=2$, and each $l\in\operatorname{supp}c$ satisfies
$$
 |2x_l-y_l|=1,\qquad v_l x_l\ge0,\qquad v_l(2x_l-y_l)>0.
 \tag{2}
$$
In the applications outside $R$ any coordinate satisfying the absolute equality in (2) has absolute $x$ value $0,1/2$ or $1$. Thus the finite exclusions in the companion imply that **no processed residual coordinate belongs to this support**: a magnitude above one is impossible in (2), and the deepest participating magnitude below one would force its excluded slice maximum. Every participating terminal coordinate has absolute $x$ value zero or one.

We will use the normal test in its contrapositive form: if a response fails at a boundary point, such a normalized supporting functional with $v\cdot y\le0$ exists, by compactness of the polar.

## 2. A center with at most one surviving neighbor

Suppose $i$ has degree $d\ge2$ and we can run the residual rule on $R=[n]\setminus\{i\}$ so that among $N(i)$ only a fixed $j\in N(i)$ can be terminal, on every branch. If none can survive, use any such $j$.

For $|x_i|>1/2$ use a matched magnitude $3/2$ on $i$, zeros on $N(i)$, and the residual family on the other coordinates. The center and neighbors satisfy strict coordinate inequalities $|2x_l-y_l|<1$. A failure would therefore give a mass-two polar support entirely on an independent terminal set, impossible. These responses cost $2^{n-d}$ directions.

For $|x_i|\le1/2$ use the stated residual family on $R$. Give $i$ magnitude $\varepsilon\in(0,1)$, with the sign assigned to $j$. These cost $2^{n-1}$ directions. We claim that all sufficiently small $\varepsilon>0$ work. This is the only limiting argument.

Suppose there were missed points $x=x^{(m)}$ for $\varepsilon=\varepsilon_m\downarrow0$, with $|x_i|\le1/2$. Choose the residual string by the companion and pass to a subsequence so that $x$ converges to $x^*$, the residual string and its removal history are fixed, and the normalized failing normals $v$ converge. Write $c=|v|$ and denote limits by stars. At the limit all coordinate inequalities hold (the response at $i$ tends to zero), so (2) applies to the limiting normal. By (1) its support must contain $i$ and a terminal neighbor, hence
$$
 c_i^*,c_j^*>0,\qquad |x_i^*|=1/2,\qquad x_j^*=0.
 \tag{3}
$$
Indeed $|x_j^*|$ can only be zero or one and the edge $ij$ rules out one. In particular $j$ is terminal. Put $u=1/2-|x_i|\ge0$. Since $\sum c_l\le2$ and $v\cdot x=1$,
$$
 0\ge v\cdot y\ \ge\ \sum_l c_l\big(1-|2x_l-y_l|\big).
 \tag{4}
$$
Only $i$ can give a negative summand. Its sign must be wrong for large $m$ (otherwise its summand is positive), and the matched terminal sign at $j$ gives
$$
 2 c_j|x_j|+2c_i u\le\varepsilon c_i.
 \tag{5}
$$
Here and below we use $|x_j|<1/2$ and $|x_i|\to1/2$. Thus $|x_j|,u=O(\varepsilon)$.

Now flip the sign on $j$ and all signs needed to preserve the same residual history. More precisely, for each equal-sign removal $p$ at an edge $pq$ draw a pointer $p\to q$, toward the retained vertex. Flip every vertex whose pointer chain ends at $j$, including $j$. Equalities of signs at those removals persist, and neither vertex removed at a different-sign step is flipped. Thus this is a genuine second response of the family, and the sign at $i$ becomes correct. On the flipped processed coordinates the inequalities $|2x_l-y_l|\le1$ still hold: following pointers backwards from $j$, its absolute $x$ value tends to zero, and whenever the retained coordinate has absolute value at most $\delta_r/2$, the removed one does too by the sign-selection property in §1. Scales increase along this backwards traversal, so the assertion follows inductively. Only $j$ itself can now violate the coordinate bounds.

Take a failing normal for this second response and pass again to a convergent subsequence. For brevity write $b$ for its absolute coefficients and $b^*$ for their limit. At the limit (2) applies again and the same support argument gives $b_i^*,b_j^*>0$. Put
$$
 F=\{l:b_l^*>0,\ |x_l^*|=1\}.
$$
These are terminal coordinates distinct from $j$, matched in sign, not flipped. Applying (4) to the second response gives
$$
 2 b_j |x_j|\ \ge\ (\varepsilon+2u)b_i+
       2\sum_{l\in F} b_l(1-|x_l|).
 \tag{6}
$$
In particular all displayed deficits are $O(\varepsilon)$ by (5) and positivity of the limiting coefficients. But the **fixed** polar vector $b^*$ has $b^*\cdot |x|\le1=b^*\cdot|x^*|$. On its support, only $i$ has limiting absolute coordinate different from zero or one. Discarding other nonnegative zero-limit terms gives
$$
 b_j^*|x_j|\le b_i^*u+\sum_{l\in F} b_l^*(1-|x_l|).
 \tag{7}
$$
Replacing $b$ by $b^*$ in (6) costs $o(\varepsilon)$, contradicting (7) since $b_i^*>0$. This proves the claim. Both families respect negation, and together use $2^{n-1}+2^{n-d}\le3\cdot2^{n-2}$ directions.

## 3. Finding the center

If some vertex $i$ has two leaf neighbors, there is a simpler argument. For $|x_i|<1/2$ give $i$ response zero and recurse on all other coordinates. Its strict coordinate bound excludes it from (2). For $|x_i|\ge1/2$ give $i$ a matched magnitude $3/2$, give the two leaves zero, and recurse on the rest. The center has strict coordinate bound; the two leaves satisfy the weak bound and have no edges to each other or the remaining vertices. Thus a failure in either branch contradicts (1) and §1. The cost is $2^{n-1}+2^{n-2}$.

Otherwise let $i$ have minimum degree $d$ among vertices of degree at least two. The set $Q$ of its nonleaf neighbors has size $d$ or $d-1$. Partition the induced graph on $Q$ into a minimum number $t$ of disjoint paths, singletons allowed. Choose one endpoint per path. These endpoints are pairwise nonadjacent, or else two paths could be joined. Therefore each chosen endpoint has at most $|Q|-t$ neighbors in $Q$ and at least $d-1-(|Q|-t)$ neighbors outside $\{i\}\cup N(i)$, since it is not adjacent to the possible leaf. This gives at least $t-1$ external choices per endpoint, or at least $t$ if $i$ has a leaf.

If $i$ has a leaf, greedily match all $t$ chosen endpoints to distinct external helpers. Otherwise match $t-1$, leaving one path without a helper. Process each path in its order toward the chosen endpoint, appending its helper if any. At each step take the next two still remaining vertices of that path as an ordered edge, the first vertex removed on both branches. Continue on the surviving suffix. On a helped path at most the helper can remain; on the one unhelped path at most its chosen endpoint can remain. Finish with arbitrary residual edges. Thus at most one fixed neighbor (the leaf, or the unhelped endpoint) can be terminal, as required in §2.

## 4. Matching and isolated vertices

Suppose $G$ is a matching with possible isolated vertices. A transversal $B$ contains all isolated vertices and one endpoint per edge. Each such $B$ has the full complement of $2^{|B|}$ uniform signed responses supported on it (zero elsewhere). Together they number $2^n$.

At any point take a dominant transversal: in each pair choose an endpoint of larger absolute coordinate, breaking ties arbitrarily. Use any matching signs on nonzero chosen coordinates. This works even on zero coordinates with arbitrary sign choices there. Indeed for any active normal let $A$ be the sum of its absolute coefficients on chosen nonzero coordinates, $B_0$ the sum on chosen zeros, and $D$ the sum on omitted positions. Every omitted coordinate has absolute value at most $1/2$. Failure would imply
$$
 A\le B_0,\qquad 1\le A+D/2\le (A+B_0+D)/2\le1.
$$
Hence every contributing chosen nonzero coordinate is unit and every contributing omitted coordinate has absolute value $1/2$. The support cannot contain a diamond edge since an omitted half-coordinate has a chosen mate of absolute value $1/2$, not a unit or zero. This contradicts (1).

If every transversal cube is present, $K$ is the product of the associated diamonds and intervals: the product's vertices are exactly all these signed transversal points, and the inequalities of the product hold throughout $K$. In this case the ordinary cube argument after a linear change of coordinates proves the required equality. Otherwise choose a transversal $B$ missing its cube. By compactness there is $\kappa\in(0,1)$ such that at every $x\in K$ some $l\in B$ has $|x_l|\le1-\kappa$. Choose $0<\epsilon<\kappa$. In the $B$ family omit its two constant sign strings, and in each string with a single exceptional sign **at an isolated vertex**, decrease just that isolated magnitude to $\epsilon<\kappa$. For $|B|=2$ and one isolated vertex, this instruction means both remaining opposite strings have the smaller magnitude on the isolated vertex. With $n\ge3$ and $|B|=2$ there cannot be two isolated vertices.

Also modify each transversal obtained from $B$ by switching precisely one pair. In just its two constant sign strings, reduce the magnitude on the newly selected coordinate to $\epsilon$. All other families are untouched.

Every dominant transversal other than $B$ still works. If it has a chosen zero, choose a nonconstant extension, possible because each transversal has size at least two. If every chosen entry is nonzero, any positive matched magnitudes work: a failing active normal would have to vanish on the chosen coordinates, and $1\le D/2$ would contradict (1) on the independent omitted set.

We only need points for which $B$ is the only dominant transversal. Thus each chosen pair endpoint is nonzero. If some isolate is zero and $|B|\ge4$, use an ordinary unchanged extension of the signs on $B$ when one exists. More explicitly, constant nonzero signs can be extended by flipping just one zero coordinate; reducing a zero magnitude cannot spoil the dominant test. For mixed signs and at least one zero, an extension with at least two signs of each kind is possible when $|B|\ge4$, so is unchanged. For $|B|=3$ with a chosen pair endpoint, mixed prescribed signs and a zero can instead make the paired endpoint the unique minority, again unchanged. With $|B|=2$ and an isolate zero, the decrease on that zero suffices. The isolated-only $n=3$ case is supplied by [Sun and Vritsiou, Theorem 1](https://arxiv.org/pdf/2407.11331#page=3): a normalized unconditional parallelotope without diamond edges in three dimensions is the cube, as justified below.

Assume now that all entries on $B$ are nonzero. If the maximum omitted absolute value $m$ is positive, switch the choice in a pair attaining $m$ and keep all the other choices. All selected coordinates of this new transversal are nonzero; the matched response works regardless of its positive magnitudes. Otherwise a failing normal would have to vanish on the selected coordinates, so its support is independent and its total absolute mass is strictly below two by (1). Its mass $a$ on the newly omitted coordinate is at most one; that coordinate has absolute value at most $1-m$, and all the other omitted values are at most $m$. Therefore
$$
 1\le a(1-m)+(\|v\|_1-a)m
 <2m+(1-2m)a\le1
$$
since $m\le1/2$, a contradiction.

Finally suppose all omitted coordinates are zero (also covering the case of no pairs). A matching nonconstant string works with any positive magnitudes on $B$ since all nonzero coordinates are matched. For constant signs choose a deficient $l\in B$ as above. If $l$ is isolated, flip just its sign, giving it the small magnitude $\epsilon$. If $l$ is paired, switch just that pair, using the constant sign string on the new transversal. These are precisely the changes allowed above; in either case we retain all matched unit responses on $B\setminus\{l\}$ and add a single response entry of size $\epsilon$. For every normalized active normal $v$,
$$
 \sum_{j\in B\setminus\{l\}}|v_j|
 \ \ge\ 1-|v_l|\,|x_l|\ \ge\ \kappa
$$
since $|v_l|\le1$ and omitted coordinates are zero in $x$. Hence $v\cdot y\ge\kappa-\epsilon>0$. All changes preserve antipodal symmetry and save two directions.

Finally a normalized unconditional parallelotope must be a product of coordinate diamonds and intervals. Write it $A[-1,1]^n$ with $A$ invertible (the center is zero). If $D_i$ flips coordinate $i$, then $A^{-1}D_iA$ is a linear cube automorphism, hence a signed permutation by preservation of the polar's vertices. It is an involution with one-dimensional negative eigenspace. It therefore flips one coordinate or interchanges two with the same sign factor, fixing all others. Row $i$ of $A$ lies in its left negative eigenspace and thus is supported on that singleton or pair, with equal absolute entries there. The commuting involutions have disjoint such supports except for repeated pairs: a transposition cannot commute with a single flip on its pair, or another transposition meeting it in only one slot. Independence and fullness of the rows then give precisely two independent rows on each pair. The row absolute sums are one by normalization, so the pair blocks give diamonds, the singletons intervals. This justifies the low-dimensional invocation and completes the proof. $\square$

The strict theorem thus includes the graph bodies $K_H$ of the companion, and also bodies whose independent-set projections are only slightly larger than the half cube, without any restriction to half-integral vertices. It does not remove either the half-cube or the mass-two support hypothesis.
