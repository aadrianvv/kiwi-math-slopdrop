# A uniform exclusion interval after the two primitive tree actions

Research draft. Proposed proof conditional on [P](PROOF.md), [Gap](GAP.md) and [Endpoint](ENDPOINT.md). This is an extension of the same primitive spectrum argument; it does not assert optimality of the new numerical cutoff.

## 1. Statement

**Theorem.** Let $G$ be a closed primitive oligomorphic group on a countably infinite set. If its orbit counts on unordered $n$-sets satisfy
$$
 \liminf_{n\to\infty} f_G(n)^{1/n}\le \frac52 ,
$$
then $G$ is highly homogeneous, one of the two local-order groups, or one of the two homogeneous binary-branching tree groups in Endpoint §1. In particular no primitive lower root rate lies in $(\beta,5/2]$, for the rooted binary tree growth constant $\beta=2.483\ldots$.

For the examples we use the exact convention of Endpoint §1: rooted triple $C$ and unrooted quartet $D$ (called $Q$ by [Bodirsky–Jonsson–Pham, §3, Lemmas 11, 14 and the proof of Corollary 15](https://arxiv.org/pdf/1408.2554#page=10)). In particular the cited actions are two- and three-transitive, respectively, so primitive. Their profiles are the respective numbers of unlabelled trees (rooted and unrooted), with equal exponential base as seen by counting possible root edges. The converse in the theorem thus follows from the examples in Endpoint.

Define **near** in this paper by the new bound $5/2$, and put $t=2/5$. All inheritance statements in Endpoint §2 remain valid. The composition test of Gap §2 remains valid with $t$ replacing $q$: if a finite truncation has value greater than one at $t$, compositions already give a uniform base greater than $5/2$. We check the changes required in the proofs, notably the chart alternatives where a weaker low-arity conclusion must now suffice.

## 2. The local rooted action still follows

The strengthened Jordan-set lemma of Endpoint holds verbatim with the new meaning of near. To prove this take $G,U,\mathcal L$ as in its §2. As there we have a laminar family $\mathcal L$, a single orbit under the setwise stabilizer of $U$, every member a $k$-region for some $k\ge2$. Every finite set fits into one member, and every member contains two disjoint members. As before we use $G[W]$ for the group supported in $W$.

Use the series $F(z)$ of the nonempty subset orbits in $U$ under the setwise stabilizer. The same supermultiplication up to a factor two gives convergence for $0\le z<t$, and we retain the coefficientwise inequality
$$
 F(z)\ge z+\frac{F(z)^2+F(z^2)}2 .
$$
The coefficient of $z^2$ is one by pair homogeneity, and that of $z$ is one. If there were any excess on triples, the inequality would hold with an additional $z^3$, giving
$$
 (F(z)-1)^2\le 1-2z-z^2-2z^3
$$
for $0<z<t$, impossible near $t$. Thus all triples have the binary hierarchy type supplied by disjoint members. Consequently **all finite trace hierarchies are binary**: a node with three different children would induce an unresolved triple on three representatives. They give the rooted relation $C$ of Endpoint §2. We have not assumed there is no further excess in higher degrees.

Suppose a member $W\in\mathcal L$ does not have a two-transitive supported group. Then this holds for every member. On each, the two ordered-pair orbits on distinct points are a tournament and its opposite, since there is one unordered-pair orbit and no pair can be interchanged. These tournaments are linear orders. Indeed take any triple inside $W$. A submember contains the distinguished pair and excludes the third point. Its supported group is transitive there and fixes that point, so the two incident edges from the point have the same direction. There is no cyclic triple. More generally every submember is convex in this order, by the same transitivity with each external point.

For nested members the orders agree up to reversal, by invariance under the smaller supported group and uniqueness up to reversal. This gives a global order on $U$, canonical up to reversal under its setwise stabilizer: choose the order of one reference pair and test each comparison in a member containing the pair and both test points. Such members exist and are nested for the given test. Every member is convex. Hence all full **plane** binary trees occur as ordered finite traces: take disjoint submembers in their indicated order and recurse. This gives at least half the Catalan number $\frac1n\binom{2n-2}{n-1}$ of orbits on $n$-sets, impossible for a near action.

Thus $G[W]$ is two-transitive for each member. We show by induction on tuple length that **every** labelled matching of finite rooted shapes within $W$ is realized by $G[W]$, simultaneously for all members. Singletons are immediate. In a larger tuple pick one representative in each top child, and match the ordered pair of representatives first by $G[W]$. The moved and target copies of each child now fit **together** in a proper submember of $W$ avoiding the opposite representative. Indeed for each further point of that child a member contains it and its representative but not the opposite one, by the rooted triple rule. Use separation for a singleton child and take the largest of the finitely many nested witnesses containing the representative. The two resulting submembers are disjoint by laminarity. Correct each matching by induction independently. This proves the assertion.

Every finite pair of tuples in $U$ fits together into some member, so $G[U]$ is the full homogeneous rooted group by closedness. We may use Endpoint from the local consequences at the end of §3 through §5 unchanged. In particular the compression, substitution, root-slide and quartet arguments give exactly the rooted or unrooted action globally. This proves the strengthened lemma here.

## 3. Charts at the new bound

Assume from now on that $G$ is near and primitive, closed and not highly homogeneous. Unless already classified by §2, we may assume there is **no** parameter-definable 2-region with infinitely many pairwise disjoint translates in the original action. The finite-chart rule of Gap §2 applies: all its growth contradictions are factorial or of base three. Thus it suffices to exclude an infinite-fibre chart.

Gap Lemma 2 holds with $t$ in place of $q$, including for the generalized charts there with exterior representatives. Its two preliminary composition tests still give contradictions since $2t/(1-t)>1$ and $t/(1-t)+t>1$. For a fibre $F_0$ and $H=G[F_0]$, the conclusion gives finite-exterior stabilization of tuple orbits as in that lemma, and
$$
 \sum_{r\ge1} a_r t^r\le1,\qquad a_r=f_H(r).
 \tag{1}
$$
As in Gap Lemma 3, $a_1=1$ since $2t+t^2/(1-t)>1$, and $a_2\ne1$ by the case assumption. Monotonicity gives $a_2=a_3=2$, since
$$
 t+2t^2+3t^3/(1-t)>1 .
$$
The identical pair-colour proof yields a matching or two infinite classes. In particular $a_r\ge1+\lfloor r/2\rfloor$. Their sum at $t$ is
$$
 \frac1{(1-t)(1-t^2)}-1=\frac{62}{63}.
$$
Thus $a_r=1+\lfloor r/2\rfloor$ through size **four**, by $t^4>1/63$. We cannot use the earlier argument assuming the same through size six.

## 4. Two classes

Let $F_0=P_0\sqcup P_1$ and $H^+$ preserve both classes. In addition to the minimal patterns through size four, all sets with class counts $(3,2)$ in that order are equivalent under $H^+$. In fact the number of orbits on sets with class counts $(r,2)$ for $r>2$ is nondecreasing in $r$: fix the two-set in $P_1$ setwise and use ordinary profile monotonicity on $P_0$, since the two-sets in $P_1$ are all conjugate under $H^+$. As $r>2$, no further identifications between sets of these ordered counts arise in $H$. A split at $r=3$ would therefore add at least
$$
 t^5/(1-t)>1/63
$$
to the minimal sum, a contradiction.

Gap Lemma 4 applies unchanged: it needs homogeneity through four on each single class, and uses the case assumption on 2-regions in $G$. In more detail, a further generalized chart in $P_0$ would give a transitive supported region there. The pair labels under $G[P_0]$ are then forced constant by the equal-incident-pair and four-point argument of that lemma. This gives the prohibited region in $G$.

For each opposite set $S\subset P_1$ of size one or two, the projection on $P_0$ of its setwise stabilizer in $H^+$ is homogeneous on **three**-sets by the preceding counts. Consequently so are the closed finite-exterior projections $K_{C,S}$ of Gap §6, for sufficiently large finite exterior tuples $C$ preserving the partition. They are primitive and near. As in that section a chart with infinite fibres in such a projection lifts to a prohibited generalized chart in $P_0$, including the exterior representatives. Thus these projections are highly homogeneous by the finite-chart rule: neither local-order group is homogeneous on triples. From here the stabilization, common single-point projection, and endless indiscernible triviality argument of Gap §6 applies without change. Indeed the profile of $H^+$ is at most $2t^{-n}$ by (1), giving the same monadic NIP input. We get a highly homogeneous supported subgroup on $P_0$, contradicting the case assumption.

## 5. Matching

For the matching block set $I$, use again the closed block actions $K_C$ from Gap §5 with sufficiently many positions $C$ fixed outside $F_0$ to preserve the matching. They are primitive and near, homogeneous on subsets through size four by the transversal counts. If one is not highly homogeneous, it has an infinite-fibre chart by the finite-chart rule. Exactly as in Gap §5 and Endpoint §6, pull this back to the union of the two-point blocks of the domain. The generalized chart has exterior representatives: one may use a point above a different block position to name the old fibre position, and the block parameters are outside the transitive domain. The new supported action preserves the matching and has only two unordered-pair orbits by §3. Thus cross pairs are conjugate, so on the corresponding fibre of blocks $K_C$ has a supported pair-homogeneous action. The block chart itself gives definability with parameters and infinitely many pairwise disjoint translates of this fibre. By §2 the action of $K_C$ is the full rooted or unrooted binary tree group. The rooted case has two shapes on four leaves and is impossible. The unrooted case must still be considered.

The groups $K_C$ are decreasing under enlargements of $C$, and are from a finite list of permutation-isomorphism types: the five highly homogeneous groups by Cameron and the unrooted group. Hence they stabilize. Indeed their sequences of orbit counts on injective tuples range over a finite set. Take a finite list of arities distinguishing the distinct sequences; the maxima at all those arities are attained simultaneously by enlarging $C$. Further refinements then have the same counts at all arities, hence identical partitions, so by closedness the groups are equal.

The actual block image $K$ of $H$ is this stabilized group. It is contained in each $K_C$, and the reverse inclusion follows by matching finite lists of blocks: for $r$ blocks take $C$ enlarged to stabilize all tuple orbits in the fibre through length $2r$ in Gap Lemma 2, and use density to realize the block matching. As in Gap §5 the block projection takes closed sets to closed sets, by compactness of the choices of lifts through two-point fibres.

With arbitrary numberings within the blocks the flip kernel $W\le\mathbb F_2^I$ of $H\to K$ is closed and invariant under $K$. It lacks single flips by the nonexistence of nonidentity finitary permutations in $G$ (Gap §3). We claim $W$ consists only of constant vectors. If $K$ is highly homogeneous, a nonempty finite parity check vanishing on $W$ by properness holds on every set of that size. Replacing one point gives the claim.

For the unrooted group, fixing a block $a\in I$ gives the full homogeneous rooted group on $I\setminus\{a\}$: read a rooted triple with distinguished pair $x,y$ by the quartet split $az\mid xy$. This is the homogeneous rooted structure since every finite rooted tree is obtained by adjoining the leaf $a$ at its root, and quartets involving $a$ determine all the others as in Endpoint §5. If some $w\in W$ has different bits on $x,y$ choose $a$ distinct from them. In that rooted action one may swap $x,y$ with support on their hull (Endpoint §3). The sum of $w$ and its image then has bit one at $y$ and support in this hull. By two-transitivity of the rooted action, while fixing $y$ we can move $x$ to $x'$ so the hull of $x',y$ avoids any given finite list of points other than $y$: add a cherry at $y$ in the finite rooted tree and realize it by homogeneity. Thus $W$ approximates a single flip, impossible by closedness. This proves the claim.

For a triple $T$ of blocks the pointwise stabilizer $K_{(T)}$ has no proper open normal subgroup. For the highly homogeneous groups this is the finite-point-stabilizer argument of Gap §5. For the unrooted action, root at one of the three as above; it suffices to prove the same for a finite nonempty point stabilizer in the full rooted action.

Indeed let the fixed set be $A$. An open normal subgroup of the stabilizer contains the pointwise stabilizer of $A\cup P$ for some finite $P$ disjoint from $A$. Let a finite partial rooted isomorphism fixing $A$ be given, with domain and range containing $A$. We can place a copy $P'$ of $P$ over $A$ so that the partial map still preserves the rooted shape after fixing $P'$ pointwise. To see this, any finite tree extending the rooted tree on $A$ has, on each of its original edges and the extra stem above its root, a finite list of attached side trees, read towards the leaves; this follows by suppressing unary nodes after deletion of the other leaves. On each edge put the list for $P$ **before** the list for the union of the domain and range. Realize this tree over the given union by homogeneity. The lists for $P'$ remain initial and unchanged on restriction to either side, so the desired extension preserves the tree. By conjugacy the subgroup contains the pointwise stabilizer of $A\cup P'$, and by homogeneity this realizes the original partial matching. Thus the subgroup is dense, and being open it is the whole stabilizer.

On the preimage of $K_{(T)}$ in $H$, the flip difference on any two of the three blocks is a homomorphism to $\mathbb F_2$. It factors through $K_{(T)}$ by constancy of $W$, and the resulting kernel is closed by the closed-set property of the projection. It is open by finite index, hence the flip difference vanishes. Therefore the setwise stabilizer of $T$ induces a group on its six lifts of order **dividing twelve**: its action on blocks has order dividing six and the group of lift permutations fixing the three blocks individually has order at most two. It cannot act transitively on the eight transversals by orbit–stabilizer. But all transversals are conjugate by the minimal triple count in §3. This contradiction excludes the matching.

The two alternatives having been exhausted, the finite-chart rule proves the theorem. $\square$
