# Comparing linear extensions and testing equality in the generalized Stanley inequality

*Research draft, 13 December 2026. For independent review.*

Let $e(P)$ be the number of linear extensions of a finite poset $P$. The **height** is the maximum cardinality of a chain.

**Theorem.** Under deterministic polynomial-time many-one reductions, the following problems are $\mathsf C_{=}\mathsf P$-complete.

1. Given two posets of height at most three, are their numbers of linear extensions equal?
2. Given a poset of height at most three and two specified incomparable maximal elements, is either one equally likely to come first among the two in a uniformly random linear extension?
3. Given a poset of height at most three and two specified minimal elements, are they equally likely to be the first element in a uniformly random linear extension?
4. For each fixed $k\ge2$, does equality hold in the generalized Stanley inequality for a specified element with $k$ other elements pinned to specified positions?

The first assertion proves the conjecture immediately before Theorem 12.4 of Chan and Pak [1, §12.4], which asks for completeness under Turing reductions. Their earlier result [2] rules out membership in the polynomial hierarchy unless it collapses. We do not preserve the separate permutation-poset restriction in [2]. The fourth assertion proves Chan and Pak's Conjecture 10.1 in [3], which asks for completeness for sufficiently large $k$, and reaches the exact threshold $k=2$ given their polynomial-time results for $k\le1$. The last step from relative extension counts to the generalized Stanley inequality uses their reductions [3, Theorem 7.1 and Lemma 4.3].

The core construction uses neither an oracle for counting extensions nor a reduction from the hardness of computing $e(P)$. It realizes a signed Boolean count by a difference of two order-polytope volumes. Its sign is preserved as well: strict comparison in each of the first three problems, in the indicated order, is $\mathsf{PP}$-complete.

## 1. Signed Boolean counts and order volumes

Fix an input to any language in $\mathsf C_{=}\mathsf P$, so membership is $f=g$ for two counts of polynomial-length Boolean witnesses satisfying polynomial-time predicates. Use witnesses of a common length, requiring padding bits to be zero. Construct a bounded fan-in Boolean circuit on a selector bit $s$ and the witness bits, computing the first predicate if $s=0$ and the second if $s=1$. Express the gate conditions by clauses forbidding invalid local assignments and require the output to equal one. The resulting CNF $\Phi$ includes all input bits among its variables, even unused ones. Each accepting input extends uniquely to the internal wires, whence

$$
\sum_{\sigma\models\Phi}(-1)^{\sigma(s)}=f-g. \tag{1}
$$

For a poset $P$ on $N$ elements, assign each element an independent uniform coordinate in $(0,1)$, and impose all order inequalities strictly. The resulting region has volume $e(P)/N!$: the $N!$ coordinate orders have equal volumes and ties have measure zero. It suffices to impose generating relations, as all consequences then hold automatically.

## 2. A transfer with an exact overlap test

A state consists of two distinct poset elements with coordinates $u=(u_0,u_1)$. For a step from state $u$ to state $v$ with control pair $a=(a_0,a_1)$, add four new elements, one for each $i,j\in\{0,1\}$. The $(i,j)$ element is required to be below $u_i,v_j,a_{i\oplus j}$, with $\oplus$ addition modulo two. It has no further generating relations. Distinct steps use fresh lower elements.

Fix all coordinates except those of the new lower elements. Integrating out the latter contributes

$$
T_a(u,v)=\prod_{i,j=0}^1\min(u_i,v_j,a_{i\oplus j}).
$$

Write $Su=(u_1,u_0)$. We have $T_a(Su,Sv)=T_a(u,v)$ and $T_{Sa}(u,v)=T_a(u,Sv)$. For the moment write $u,v$ in increasing order and put

$$
\Delta_a(u,v)=T_a(u,v)-T_a(u,Sv).
$$

**Overlap lemma.** The magnitude $|\Delta_a(u,v)|$ depends only on the three unordered numerical pairs. It is positive exactly when the three open intervals between the coordinates of the respective pairs have a common point. In that case the sign is $\operatorname{sgn}(a_0-a_1)$.

*Proof.* The symmetries show that reversing any one pair exchanges the two products. For $r\in(0,1)$ use $\log r=\int_0^1([r>t]-1)\,dt/t$. In the second product interchange $j=0,1$ to reverse the control index. Subtracting logarithms gives

$$
\log\frac{T_a(u,v)}{T_a(u,Sv)}
=\int_0^1
([u_0>t]-[u_1>t])
([v_0>t]-[v_1>t])
([a_0>t]-[a_1>t])\frac{dt}{t}.
$$

The first two factors equal $-1$ on their respective open intervals and zero elsewhere, up to endpoints. The third is $\operatorname{sgn}(a_0-a_1)$ on its interval. The claim follows. $\square$

Arrange the steps in a path with consecutive steps sharing one state pair. For fixed unordered numerical state pairs and fixed labeled control coordinates, summing over the orientations of intermediate states is ordinary two-by-two matrix multiplication. Indeed, the matrix of a step in the order increasing, decreasing for each state is

$$
\begin{pmatrix}T_a(u,v)&T_a(u,Sv)\\ T_a(u,Sv)&T_a(u,v)\end{pmatrix}.
$$

When the final state is prescribed to be increasing, the difference between the two initial orientations is therefore

$$
(1,-1)\left(\prod_{\text{steps}} M_{\text{step}}\right)
\binom10=\prod_{\text{steps}}\Delta_a(u,v). \tag{2}
$$

Here $u,v$ on the right are the increasing representatives and $M_{\text{step}}$ denotes the displayed matrix. Formula (2) applies provided all further conditions on state pairs other than the endpoint prescriptions are invariant under reversing each state separately.

## 3. Encoding variables and clauses with height three

Use one control pair $X=(X_0,X_1)$ for each Boolean variable and one control pair $Z=(Z_0,Z_1)$ for each clause. We use the same letters for the elements and their coordinates. The vertex of a positive literal is $X_1$ and the vertex of its negation is $X_0$.

Start with an unrestricted initial state pair. For each control pair $D$, in any fixed order, append the following steps:

* two steps controlled by $D$, through a fresh intermediate state pair $L_D$ and ending at a fresh unrestricted pair;
* two more steps controlled by $D$, through another fresh intermediate state pair $H_D$ and ending at a fresh unrestricted pair;
* if $D$ represents the selector or a clause, one more step controlled by $D$ to a fresh unrestricted pair.

Each step starts at the preceding endpoint. Require the final unrestricted pair to be in increasing order. For each variable pair $X$ and clause pair $Z$ add

$$
L_X < Z,\qquad L_Z < H_X,\qquad X < H_Z, \tag{3}
$$

where a comparison between pairs means **all four** elementwise comparisons. For every occurrence of a literal in clause $Z$, also require

$$
X_{\mathrm{literal}} < Z_0. \tag{4}
$$

All comparisons (3) are independent of the orientations within the pairs. The comparisons (4) involve no state vertices.

This is a poset $P$ of height at most three. Indeed, apart from the new lower elements of the steps, all generating relations run from one class to another: the source class contains the $L_X,L_Z,X$ vertices and the first vertex of the final state, and the target class contains the $Z,H_X,H_Z$ vertices and the second vertex of the final state. The remaining unrestricted state vertices may be placed in either class. The new lower elements have no predecessors. The initial pair is incomparable and maximal, and imposing either orientation on it still gives height at most three. The construction has polynomial size.

## 4. Exact cancellation after conditioning

Fix the two numerical values in **each** control and state pair in increasing order, initially without specifying which element receives which value. Ignore ties. Integrating over these ordered pairs and summing over the two labelings of each accounts for the original volume, since each relabeling has Jacobian one. Let $D^-,D^+$ denote the lower and upper numerical values of a pair.

If (3) fails, there is no contribution. If any step fails its overlap test, the difference (2) is zero for every control labeling. Otherwise, for each variable $X$ and clause $Z$, the overlap tests at $L_X,H_X,L_Z,H_Z$ and (3) imply

$$
X^- < L_X^+ < Z^-,\qquad
Z^- < L_Z^+ < H_X^- < X^+,\qquad
X^+ < H_Z^- < Z^+.
$$

In particular

$$
X^- < Z^- < X^+ < Z^+. \tag{5}
$$

Interpret $X_1=X^+$ as true and $X_0=X^+$ as false. By (5), (4) forbids exactly the combination of a true literal and $Z_0=Z^-$. For any assignment to the variables, a satisfied clause therefore has $Z_0=Z^+$ forced, and an unsatisfied clause allows both choices of $Z_0$. There are no further orientation conditions on the clauses, so these allowed choices are independent for different clauses.

The absolute value of (2) is a common factor

$$
W=\prod_{\text{steps}}|\Delta_a(u,v)|
$$

independent of **all** the control labelings. By the overlap lemma, the four visits to each control contribute a positive sign together. The extra visits give precisely $(-1)^{\sigma(s)}$ for the selector and $\operatorname{sgn}(Z_0-Z_1)$ for each clause. Summing over clause labelings, every unsatisfied clause gives $1-1=0$ and every satisfied clause gives $1$. Thus after summing over control labelings the conditional difference is exactly

$$
W(f-g)
$$

by (1). In particular there is no assignment-dependent density left over.

The common weight has strictly positive integral on the region (3). For example take every pair close to the corresponding increasing pair in the following table:

| Pair | Values |
|---|---|
| $X$ | $(0.10,0.60)$ |
| $Z$ | $(0.40,0.90)$ |
| $L_X$ | $(0.20,0.30)$ |
| $L_Z$ | $(0.45,0.48)$ |
| $H_X$ | $(0.52,0.55)$ |
| $H_Z$ | $(0.70,0.80)$ |
| unrestricted states | $(0.05,0.95)$ |

These strict conditions give an open set on which every triple of intervals overlaps and (3) holds. Coordinates may be perturbed independently to avoid ties. All factors are bounded. Hence, if the initial pair is $(u_0,u_1)$, there is a positive constant $c$ such that

$$
e(P+(u_0<u_1))-e(P+(u_1<u_0))=c(f-g). \tag{6}
$$

Its exact value is unnecessary. This proves hardness both for comparing extension counts and for testing exact balance of a specified pair.

For the minimal-element variant, instead add two distinct new minimal elements $z_0,z_1$ below $u_0,u_1$, respectively, with no other generating relations, forming $Q$. This also has height at most three. In the difference of the volumes for $Q-z_0$ and $Q-z_1$, integrating out the one surviving new vertex gives initial weight $u_1-u_0$. For fixed numerical values this is the increasing-minus-decreasing weight used in (2), multiplied by the positive difference between the larger and smaller initial values. Thus

$$
e(Q-z_0)-e(Q-z_1)=c'(f-g),\qquad c'>0. \tag{7}
$$

These counts are exactly the numbers of extensions beginning with $z_0$ and $z_1$. This proves assertion 3 and, equivalently, completeness of comparing the relative numbers $e(Q)/e(Q-z_i)$ for two minimal elements of the **same** poset.

## 5. The generalized Stanley inequality

For a distinguished element $x$, let $N(a)$ count extensions with $x$ at position $a$ and with $k$ other specified elements at specified positions. The equality question is

$$
N(a)^2=N(a-1)N(a+1).
$$

For clarity we give the two final many-one transformations of Chan and Pak [3, Theorem 7.1 and Lemma 4.3] in the special case needed here.

Let $n=|Q|$. Form the series sum of a copy of $(Q-z_0)^*$, a new single element $r$, and a disjoint copy of $Q-z_1$, where $*$ denotes order duality. Add one more element $w$: put a left element below $w$ if its original lies above $z_0$ in $Q$, and put $w$ below a right element if its original lies above $z_1$ in $Q$. The two possible positions of $r$ in this poset are $n,n+1$. When $w$ is after $r$, it plays the role of $z_1$ in the right copy; when before $r$, it plays the role of $z_0$ in the dual left copy. The respective extension counts at positions $n,n+1$ are

$$
A=e(Q-z_0)e(Q),\qquad B=e(Q)e(Q-z_1).
$$

Add a disjoint three-element chain $a<b<c$ and pin $a,c$ to positions $n,n+4$. The central element $b$ can be inserted at any of $n+1,n+2,n+3$. The counts for $r$ at those three positions are therefore $2A,A+B,2B$, respectively. The generalized Stanley defect is

$$
(A+B)^2-4AB=(A-B)^2.
$$

By (7) this vanishes exactly when $f=g$. For larger fixed $k$, append $k-2$ top elements in a chain above everything and pin them in their forced positions. All three counts remain unchanged. This proves assertion 4.

All four problems are in $\mathsf C_{=}\mathsf P$: an extension is a polynomially checkable permutation, and products are counted by pairs of witnesses. For strict comparison in the first three problems use the characterization of $\mathsf{PP}$ by $f>g$ and the positive multipliers in (6) and (7). $\square$

By the further reduction to mixed volumes in [3, §5], this also gives $\mathsf C_{=}\mathsf P$-hardness, hence coNP-hardness, of the Alexandrov–Fenchel equality test on their polytope instances. We make no membership claim for general mixed-volume equality. None of the arguments above proves the height-two extension comparison case or the almost-completeness conjecture for the set of numbers of extensions of height-two posets.

## References

1. S. H. Chan and I. Pak, [*Linear extensions of finite posets*, §12.4, p. 36](https://www.math.ucla.edu/~pak/papers/LEsurvey11.pdf#page=36).
2. S. H. Chan and I. Pak, [*Computational complexity of counting coincidences*](https://doi.org/10.1016/j.tcs.2024.114776), Theoretical Computer Science **1015** (2024), 114776. [Preprint](https://arxiv.org/abs/2308.10214).
3. S. H. Chan and I. Pak, [*Equality cases of the Alexandrov–Fenchel inequality are not in the polynomial hierarchy*](https://doi.org/10.1017/fmp.2024.20), Forum of Mathematics, Pi **12** (2024), e21. [Conjecture 10.1, p. 32](https://www.cambridge.org/core/services/aop-cambridge-core/content/view/S2050508624000209#page=32).
