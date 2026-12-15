# Thomas's conjecture in the monadically NIP case

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r467.md). This is not peer review or formal verification.

Research draft, not externally verified. The argument uses the internally audited [finite homogenization and G-finiteness results](HOMOGENIZATION.md), hence on [labelled orbit wqo](UNBOUNDED.md), and uses the [guard and support construction](EXPONENTIAL.md) (E) with its [patch lemma](PATCHES.md) (P). It does not require a Ramsey expansion, a classification of primitive groups or the unlabelled age-wqo converse.

## 1. Result and scope

**Theorem.** Let $M$ be a countably infinite $\omega$-categorical monadically NIP structure in a countable language. Then $G=\operatorname{Aut}(M)$ has only finitely many closed supergroups in $\operatorname{Sym}(M)$. Equivalently $M$ has only finitely many first-order reducts up to first-order interdefinability, without parameters on the same domain.

This is the monadically NIP case of [Thomas's 1991 conjecture](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/reducts-of-the-random-graph/CACCC61310D1164F82FC166F55D3EE42) for homogeneous structures in finite relational signatures; see [Bodor, *Structures with not too fast unlabelled growth*, §1.3](https://arxiv.org/pdf/2507.16985#page=4) for the formulation. In our class a finite homogeneous presentation follows separately from [HOMOGENIZATION](HOMOGENIZATION.md). The result applies in particular at **any** exponential upper bound on unlabelled orbit growth by the known direction recalled in E §1. It does not give Thomas's conjecture in general or a statement about existential interdefinability.

The close previous results include [Bodor, Theorem 5.11](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/classification-of-omega-categorical-monadically-stable-structures/5511A2BD8D0094442186848A1BF84978) for $\omega$-categorical monadically stable structures and [Bodor, Theorem 9.11](https://arxiv.org/pdf/2507.16985#page=46) for the class with no polynomial $p$ giving the lower bound $2^n/p(n)$ on unlabelled orbit growth. Here no such small growth restriction or stability is imposed.

Finite homogenization of every reduct by itself gives only part of the argument: in a convergent sequence of groups, it eventually puts all the groups **inside** the limit. To get the opposite inclusion we will match a limit automorphism locally by induction using cuts constructed for the **smaller** group. The number of names needed to pin down a cut will be uniform, but its definition, the type counts on either side and the signatures of homogeneous presentations of the smaller groups need not be bounded in advance.

## 2. Groups and residuals

We use the topology of pointwise convergence on permutations. Each closed $J\ge G$ is oligomorphic. Its canonical relational presentation $M_J$ names every $J$-orbit on finite tuples, so has automorphism group $J$ by closedness. It is $\omega$-categorical, and all the orbit predicates are definable in $M$ without parameters, by oligomorphicity and $\omega$-categoricity. In particular $M_J$ is monadically NIP: any witness to failure, involving finitely many extra unary predicates, can be taken on this countable model by downward Löwenheim–Skolem, and the formula translated to the original language. These observations also give the stated equivalence between reducts and closed supergroups: in an oligomorphic presentation the invariant relations are precisely the parameter-free first-order definable ones.

Write $J_F$ for the pointwise stabilizer of a finite $F$. For a closed group $L$ put
$$
 L^\circ=\bigcap\{U: U\trianglelefteq L,\ U\text{ open of finite index}\}.
$$
It is closed, and inclusion of groups implies inclusion of residuals by pulling back the subgroups in the intersection. It preserves each individual class of any finite $L$-invariant partition of tuples of fixed arity: the action on the classes has open kernel, since we can fix representatives. For all $J$ above and finite $F$, $(J_F)^\circ$ has finite index and is open in $J_F$ by [HOMOGENIZATION, §4](HOMOGENIZATION.md); in particular it is oligomorphic. We abbreviate $(J_F)^\circ$ to $J_F^\circ$.

We say groups agree through arity $d$ if their orbit partitions on tuples of length at most $d$ coincide.

**Small-match lemma.** If $G\le K\le H$ are closed and $K,H$ agree through arity $|F|+2p$, then $K_F^\circ,H_F^\circ$ have the same orbits on $p$-tuples.

Indeed the finite partition into $K_F^\circ$-orbits is $K_F$-invariant by normality. Its equivalence test on $2p$ variables is therefore $H_F$-invariant as well, since we may prepend an enumeration of $F$. It follows that $H_F^\circ$ preserves each class. Conversely $K_F^\circ\le H_F^\circ$.

## 3. Absolute size of an order test

As in P, a carrier is a $\mathbb Q$-indexed indiscernible sequence of distinct singletons, not an indiscernible set. In a carrier some increasing tuple changes complete type on swapping two adjacent positions, since otherwise all permutations preserve types. With the other positions as fixed left and right pads this tests the order of any two intermediate terms. We show that for monadically NIP theories the bound $r_0$ on the necessary tuple length in P §2 can be taken **absolutely**, independently of the theory.

We use two inputs from [Braunfeld–Laskowski, *Indiscernibles in monadically NIP theories*, §2.1, Theorem 2.12](https://www.math.umd.edu/~laskow/Pubs/Distal.pdf#page=4), as in P §1. An indiscernible sequence of order type $\mathbb Q$ over the empty set, on naming a singleton, is still indiscernible strictly on either side of some cut (possibly an endpoint or at a term). An endless indiscernible sequence which is indiscernible over each of several singletons is indiscernible over all of them jointly.

**Lemma.** Every carrier has an order test of length at most nine.

**Proof.** Otherwise the complete type of any increasing nine terms of a carrier $I$ would be invariant under every adjacent transposition, hence under every permutation. Label nine terms $1,\ldots,9$ in $I$-order. Take an image $J$ of $I$ with these common terms appearing in the order
$$
 1,3,2,5,4,7,6,9,8.
$$
This is possible by an automorphism in a sufficiently saturated and strongly homogeneous elementary extension; indiscernibility and the order test persist. No consecutive triple of this displayed list is monotone in $I$-order.

Choose an order test of some length on $I$. For each potential left pad from $I$ before all nine markers choose a cut of $J$ for that singleton by the first input. Record its position among the nine markers in $J$: one of the gaps, including the exterior ones, or exactly at a marker. Choose all required left pads in increasing order with a common record, possible by infinite pigeonhole. Do the same independently on the right. The finitely many actual cuts thus chosen hit at most two markers and split the remaining markers into at most three blocks of consecutive positions in the displayed list: each record either removes one position and separates the two sides, or cuts at a gap. At least seven surviving markers in at most three blocks leave a consecutive triple inside one block.

There is an open subinterval of $J$ of order type $\mathbb Q$ containing that triple and lying strictly on one side of each actual cut. The subinterval is indiscernible over all pads jointly by the second input. Thus the increasing pairs of the triple in $J$-order have constant type over the pads. But on these three common terms the order test in $I$ with those pads distinguishes the two orientations, both present among the pairs. This contradiction proves the lemma. $\square$

## 4. Uniform cuts with independent matching

Here is the exact interface to E. There are integers $m,b$ depending only on the initial $G$ such that for **every** closed $K\ge G$, finite $V\subseteq M$ of size at least $b$ and guard $F$ of size at most $b+m$, there are a cut $B\mid D$ of $M$ into complementary sets and two guards $E_B,E_D$ of sizes at most $b+m$ with the following properties.

* $B$ is invariant under $K_{E_B}$.
* For $S=B,D$ with $V_S=V\cap S\ne\varnothing$, the pair $(|V_S|,|E_S|)$ is strictly smaller lexicographically than $(|V|,|F|)$.
* For $S=B,D$, if two tuples **both in $S$** are matched by $K_{E_S}^\circ$, the same match is possible by an element of $K_F^\circ$ supported on $S$, meaning it fixes every point outside $S$.

To see uniformity, P §4 uses only $h=r_0+2$ common terms on each side for its frame lemma. By §3 take $h=11$ in all the $M_K$, and set $m=\max(2h+1,4)$. The uniform cut-test bound and the finite type bounds used internally by E may depend on $K$; only the frame size is needed for the number of names. Choose $b>m+1$ by E §8 for $G$: every set $W$ of size at least $b$ contains $4m+4$ terms of a $\mathbb Q$-indexed indiscernible sequence of distinct points in $M_G$. This follows by Ramsey extraction and compactness with finitely many types at each length, as there. Such a sequence remains indiscernible in $M_K$.

Apply E §8 in $M_K$ with this sequence, taking $W=V$ if $|F|<b$, otherwise $W=F$. In the carrier case, a list $A$ of $2h+1$ points names a supported cut by E §4, each side containing at least $m+1$ terms of $W$. Use $E_S=(F\cap S)\cup A$ and E §3 for the matching rule on both sides. In the indiscernible set case take $a$ and three other points $A$ among the chosen terms of $W$. The cell $B=Y_a$ of E §§5–6 contains $a$ and none of the other chosen terms, and is named by $A\cup\{a\}$. Use
$$
 E_B=(F\cap B)\cup A\cup\{a\},\qquad E_D=(F\cap D)\cup A.
$$
Use E §3 for $B$ and the fresh-marker lemma E §7 for $D$. In particular it is not asserted that $K_{E_D}$ preserves $D$.

In both cases if $W=V$ the split is nontrivial on the data and either guard grows by at most $m$. If $W=F$, each guard strictly shrinks, since in the cell case $E_D$ drops $a$ and $E_B$ omits all chosen terms except the four names. This proves the interface, retaining **both** guards even when one side has no data.

## 5. Isolation from below

Fix a closed $H\ge G$. Put $s=b+m$. For every $E$ of size at most $s$, choose a finite $T_E\supseteq E$ with
$$
 H_{T_E}\le H_E^\circ .
$$
This uses openness from §2. There is a common bound $t\ge s$ for $|T_E|$: take representatives for the finitely many $G$-orbits of guards and transport the witnesses. No equivariant choice is necessary.

Suppose now $G\le K\le H$ are closed and $K,H$ agree through arity $s+4t$. For every guard $|F|\le s$, every finite $V$ and every $h\in H_F^\circ$, we show there is a $k\in K_F^\circ$ agreeing with $h$ on $V$. Use induction on $(|V|,|F|)$ in lexicographic order. For $|V|<b$ this is immediate from the small-match lemma on an enumeration of $V$.

Otherwise use the cut and guards from §4 for $K$. By the small-match lemma on the union of $T_{E_B},T_{E_D}$, of size at most $2t$, take $k_0\in K_F^\circ$ agreeing with $h$ there. Then
$$
 u=k_0^{-1}h\ \in\ H_{E_B}^\circ\cap H_{E_D}^\circ .
$$
Crucially $u$ preserves the two sides. Indeed $B$ is $K_{E_B}$-invariant, so also $H_{E_B}$-invariant by agreement at arity $|E_B|+1$. This uses the guard on $B$ even if all data are in $D$.

For each nonempty $V_S$ induction matches $u$ there by $K_{E_S}^\circ$. Both the source and target tuple lie in $S$, so by §4 make that match by $k_S\in K_F^\circ$ supported on $S$. Take the identity for an empty side. Now $k_0 k_B k_D$ is the required match. This proves the induction, and closedness gives $K_F^\circ=H_F^\circ$ for all the stated guards.

At $F=\varnothing$ we get $H^\circ\le K$. For any $h\in H$, choose $k\in K$ agreeing with $h$ on $T_{\varnothing}$ by the original bounded-arity agreement. Then $k^{-1}h\in H^\circ\le K$, so $H=K$.

## 6. Arbitrary limits

Suppose there were infinitely many distinct closed groups $H_i\ge G$. Pass to a subsequence for which each finite arity's orbit partition is eventually constant, by finite coarsening of the $G$-orbit partitions and diagonalization. These stabilized partitions are the orbit partitions of a closed group $H\ge G$: let $H$ preserve each stabilized class individually. Any stabilized match of tuples extends by one point in either direction using an $H_i$ at which both relevant arities have stabilized. The matches respect equality and restrictions, so back-and-forth realizes every stabilized match by an element of $H$, as required.

By [HOMOGENIZATION, §2](HOMOGENIZATION.md) applied to $M_H$, the group $H$ is determined by preservation of its tuple orbits through some finite arity. Thus $H_i\le H$ eventually. By stabilization the groups also agree eventually through the fixed arity in §5 for this $H$. Hence $H_i=H$ eventually, a contradiction. $\square$
