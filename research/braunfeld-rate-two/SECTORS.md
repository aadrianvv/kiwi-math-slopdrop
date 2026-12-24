# The primitive endpoint at three and the sector actions

Research draft. Conditional on the proposed proofs [P](PROOF.md), [Three](THREE.md) and the dependencies specified there. Not externally verified.

## 1. Two separate statements

For a countably infinite closed primitive oligomorphic permutation group $G$ let
$$
 \lambda(G)=\liminf_{n\to\infty} f_G(n)^{1/n}
$$
using unordered sets, as in Three. A **chart** over a finite real tuple $A$ is an $A$-definable surjection from a transitive real orbit of $G_A$ to an infinite $A$-definable linear order, in the canonical structure, allowing imaginary positions.

**Theorem A (infinite charts).** If some chart has infinite fibres and $\lambda(G)\le31/10$, then $G$ is one of the two homogeneous binary branching leaf groups $C,D$ of [Endpoint §1](ENDPOINT.md).

**Theorem B (finite charts).** Suppose all charts have finite fibres and $\lambda(G)<\infty$. Then either $G$ is highly homogeneous or it is one of the two sector actions with an integer $k\ge2$ and $\lambda(G)=k$. These are the groups preserving sector numbers on a circle of circumference $k$, either exactly or allowing global reversal, as described in §§5–6.

**Corollary.** There are exactly eleven closed primitive permutation-isomorphism types with $\lambda(G)\le31/10$: the nine exceptions in Three, and the standard circular digraph $\operatorname{Aut}(S(3))$ and its extension by reversal. In particular equality $\lambda=3$ gives exactly these last two and the limit exists. There is a gap above three; we do not propose $31/10$ as the next rate.

The polynomial-denominator lower bound at three in Three does not by itself entail this equality classification. Here we keep track of what happens when binary-labelled compositions no longer directly contradict the growth assumption.

## 2. Exact thresholds for the infinite-chart argument

Put $t=10/31$. Throughout §§2–4 replace the weak lower root bound in Three by $1/t$. Its inheritance in Three §1 is unchanged. For any family of ordered composition words distinguished on sets over a fixed finite tuple, with $c_r$ choices at size $r$ and $c_1\ge1$, we have
$$
 \sum_{r=1}^R c_r t^r\le1
 \quad\text{for every }R .
 \tag{1}
$$
The recurrence in Three §5 gives a strictly larger lower root otherwise. In particular two choices at every size with a further choice even just at size two are impossible, since
$$
 2(t+t^2+t^3+t^4)+t^2-1
 =\frac{42599}{923521}>0 .
 \tag{2}
$$
A third at size one instead is also impossible.

Here are all the additional changes to the numerical arguments of Three **outside** the fibre lemma.

1. Both tree counts of Three §2 have bases greater than $31/10$. For the binary/ternary count, replace $u^3$ by its tangent at $2/3$ in the polynomial there, i.e. replace $u^3/6$ by $(2/3)^2u/2-(2/3)^3/3$. At $z=t$ the resulting quadratic is
$$
 \tfrac12 u^2-\frac{6277}{8649}u+\frac{692632}{2413071},
 \qquad \text{discriminant }-\frac{3542455}{74805201}.
$$
For the unary/binary count $(1-t)^2-2t=-179/961$. Thus the same contradictions hold just below $t$. Plane binary trees have base four. In particular the two versions of Three Lemma 1 (coinfinite finite unions, or infinitely many disjoint translates) hold for primitive groups with the new weak bound that are not highly homogeneous.
2. The rooted-forest truncation in Three §8 now uses ten nonempty sizes. By $b_0=1$ and
$$
 b_r=[z^r]\prod_{i=1}^r(1-z^i)^{-b_{i-1}},
$$
these give $1,2,4,9,20,48,115,286,719,1842$. Directly
$$
 \sum_{r=1}^{10}b_rt^r-1
 =\frac{9312489848109}{819628286980801}>0.
$$
3. The class-type product in Three §8 uses sizes through **four** instead of three. A non-pair-homogeneous action on an infinite class has at least two set orbits at sizes two through four, by monotonicity. The resulting product bound beats two since
$$
 (1-t)^{-1}\prod_{i=2}^4(1-t^i)^{-2}-2
 =\frac{132623019744993450100271749}{10769019600112701372307002861}>0.
$$

All uses of monadic NIP there require only the exclusion of factorial lower bounds. Thus Three §§2–4 and 6–8 work with the new weak lower root bound and $A_H(t)\le1$ in place of $A_H(1/3)\le1$, using the changed truncations and replacing $r!3^r$ by $r!t^{-r}$ for the uniform tuple bounds. This does **not** use the finite-chart rule at three from Three §5.

## 3. Infinite ordered fibres and a unique extra marker

Suppose the hypotheses of Theorem A hold. The highly homogeneous actions cannot have such a chart. Indeed each contains the full automorphism group of a rational linear order by Cameron's classification as in [Gap §5](GAP.md). Over finite parameters the latter group is transitive on increasing pairs in each complementary interval. A position equivalence on a union of such intervals is indiscrete or equality on each, and a class containing points from different intervals contains the whole of each by independent motions. Hence there cannot be infinitely many infinite classes.

Fix the chart $\pi:D\to V$ with infinite fibres over $A$, and set $F_w=\pi^{-1}(w)$ for $w\in V$. We permit finite imaginary parameters, using real representatives for the growth bound. Call the following a **marker** over a finite tuple $T$ including $A$: an infinite position orbit $I$ under $G_T$, a real orbit $O$ disjoint from $\pi^{-1}(I)$ and an equivariant surjection $s:O\to I$.

At each $w\in I$ there are two labels at every positive size, as in Three §5: use only ordinary points from $F_w$, or include one marker over $w$ and fill the rest with ordinary points. The data of words are read using the maps $\pi,s$ on the disjoint sets. For additional labels within a part one can transport any fixed set orbit under $G_{T,w}$ to all positions of $I$. All choices are realized by selecting points in the separate parts, and no matching over $T$ can confuse the labels.

By (2) the following are forced:

* $s$ is bijective, for otherwise two markers at one position give a third label at size two. Denote the unique marker by $o_w$.
* $G_{T,w}$ acts pair homogeneously on $F_w$, since two ordinary pair types would again give a third label.
* No second disjoint marker orbit onto $I$ exists, using a third label at size one.

If we enlarge $T$ keeping $w$ in an infinite orbit $J\subseteq I$, the existing bijective marker restricts to a bijective marker over $J$. Its source is still one orbit because the transport is unique. Thus all three assertions remain true.

**Claim.** Over $T$ together with any finite list from outside $F_w\cup\{o_w\}$, the orbit of $w$ remains infinite.

Suppose not. At the first failure, writing $T'$ for the parameters just before it and $e$ for the next real, the infinite orbit $J$ over $T'$ collapses at $w$ to a fixed position over $T'e$ (finite orbits in orders are fixed pointwise). Thus $w$ is transported from the orbit of $e$ over $T'$ by an equivariant surjection.

If $e$ is neither in $\pi^{-1}(J)$ nor among the existing markers over $J$, this gives a forbidden second disjoint marker. If $e=o_x$ for $x\in J$, then $x\ne w$ and the bijection gives an equivariant function $J\to J$ sending $x$ to $w$. This is impossible: by transitivity every point moves strictly in the same direction, so iterating produces infinitely many distinct positions fixed over $T',x$, contrary to oligomorphicity. Finally suppose $e\in F_x$ with $x\in J$, $x\ne w$. The same argument implies that over $T',x$ the orbit of $w$ is still infinite, now omitting $x$. The orbit of $e$ over these parameters is in $F_x$ and provides a marker disjoint both from the ordinary fibres on this new orbit and from their existing markers (since $F_x$ is an ordinary fibre over the old $J$). This too is impossible. The claim follows.

In the marker case we get a 2-region at once. Fix successively all real points outside $F_w\cup\{o_w\}$, in increasing finite tuples $C$. By the claim, over $T,C$ the position $w$ still has an infinite orbit. The group additionally fixing $w$ fixes $o_w$ automatically and acts pair homogeneously on $F_w$. Its restrictions there have at most $r!t^{-r}$ orbits on injective $r$-tuples: simply use the ordinary set types as labels on the infinite position orbit and apply (1). The bounded decreasing partitions stabilize in each arity, so their pair matchings extend by back-and-forth to elements supported on $F_w$. In detail, any stabilized matching extends in either direction by taking $C$ large enough for the next arity, and the resulting bijection extended by identity preserves every finite tuple orbit of $G$ since exterior test points are fixed eventually, including $o_w$. Closedness gives membership. Thus $F_w$ is a parameter-definable 2-region with infinitely many disjoint translates. The disjoint-translate version of Three Lemma 1, with §2 above, gives the tree conclusion.

## 4. No marker

Suppose there is no marker over any such finite tuple. Then no $w$ can newly become fixed upon adding one real $e$ except possibly when $e\in F_w$. Indeed the equivariant map from the orbit of $e$ onto the former infinite orbit $I$ of $w$ would itself provide a marker if $e$ were outside $\pi^{-1}(I)$. If $e\in F_x$ with $x\ne w$ in $I$, naming $x$ preserves infinitude of the orbit of $w$ by the strict iteration argument of §3, and now the map provides a marker.

Thus every $w$ still has an infinite orbit over $A$ with any finite tuple from outside $F_w$. As in Three Lemma 5 the restriction groups fixing these parameters and $w$ have bounded tuple partitions, stabilizing in each arity to those of $H=G[F_w]$. Here $A$ is exterior and the converse inclusion is automatic. Formula (1) gives
$$
 A_H(t)=\sum_{r\ge1} f_H(r)t^r\le1.
$$
If $H$ is not transitive, it has exactly two point orbits, one infinite and the other a singleton: three orbits give a third label at size one, and two orbits each of size at least two give a third label at size two, both excluded by (2) since two labels persist at every size. The action on the infinite orbit is pair homogeneous for the same reason at size two. It is supported there since the exceptional point is fixed. This gives a parameter-definable 2-region with infinitely many disjoint translates, as required. If $H$ is transitive, Three §§6–8 apply with the changes in §2 above to give the same tree conclusion. This proves Theorem A.

## 5. Finite charts: choosing all colours together

Now assume Theorem B's hypotheses, with $G$ not highly homogeneous. By P §§2–3, some chart exists and there is no infinite region with supported action highly homogeneous there. The inputs here are unchanged: the canonical theory is monadically NIP by the factorial obstruction, the stable case would be a pure set by the stable growth dichotomy and primitivity, and Simon's theorem supplies the ordered quotient in the unstable case.

No definable surjection from a real set onto a linear order can have infinitely many infinite fibres: over the parameters, one real orbit would have infinite intersection with infinitely many fibres. Thus all chart orders and their transitive restrictions to new charts have topological rank one, as in P §5. Here we use the finite-chart hypothesis, not the conclusion of Theorem A.

Take a maximum-size system of the following kind, allowing the finite real tuple $A$ to vary:

* disjoint $G_A$-orbits $D_1,\ldots,D_k$ of real points;
* $A$-definable maps from them into a common linear order of positions, each with dense image, where we take the order to be the union of the images and require it to be dense without endpoints.

Definable here permits comparison of definable cuts by inclusion, since any fixed finite family of maps to cuts has a definable comparison, and its image order can be presented by quotienting the union of the domains. One orbit is possible by existence of a chart, and every such system gives $k^n$ different $n$-set orbits over $A$ by selecting increasing positions in prescribed colours. Thus $k\le\lambda(G)$, so a maximum is attained. The image of each colour has the same internal completion as the common order.

Each map, regarded as a chart onto its own image, is **clean** as in P §5. For if two disjoint definable parts of one colour projected densely on an open subinterval, name all witnessing parameters, keep every other colour on the same interval, and work in a nonempty open subgap over these parameters. To be precise, one can name endpoints inside the interval from the first image and cut at all finitely many parameter-definable cuts of that image. Every nonempty orbit of positions in this gap from the first image is dense there by P §5. This applies to the two new parts, since one may take any individual real orbit there from each. For the other colours the same conclusion holds: the completions agree equivariantly, so the cuts over these parameters give the same gaps, and each image order is itself a transitive chart order of rank one. All names can be taken real. This gives $k+1$ dense colours over a common base, a contradiction.

P §5 Lemmas 2 and 3 now apply to **each** chart. Their proofs for an already clean chart use the one-cut observation (a factorial obstruction), endless indiscernible triviality and primitivity, with no further bound on the number of colours. In particular:

1. A cut of the common completion over $AB$ for a finite real tuple $B$ is over $A b$ for an individual entry $b$.
2. A real element $b$ defines at most one such cut over $A b$; at an actual position of any of the colours, the only possible $b$ is its own real representative. Thus all maps are injective and their images are pairwise disjoint.

There is no additional real orbit giving a cut. Such an orbit would map to a dense set of cuts in the first image order by [Simon, Lemma 3.5](https://arxiv.org/pdf/1807.07102v5#page=20), just as in P §6. This again contradicts maximality. Consequently the union
$$
 L=D_1\cup\cdots\cup D_k
$$
is a real linear order with $k$ dense colours, and the cuts over $AB$ are precisely its points in $B$. The orbit of a finite tuple in $L$ over $AB$ is determined by equality, order, colours and comparisons with $B\cap L$. Indeed for each colour use P Lemma 2 in the common gaps, then add already matched entries to $B$. Every increasing colour-preserving automorphism of $L$ thus extends by identity off $L$ to $G$, by testing each finite tuple with its exterior entries named. This also permits arbitrary increasing colour-preserving finite matchings supported on an open subinterval by dense-colour back-and-forth. In particular $k\ge2$, since otherwise the region has highly homogeneous supported action.

## 6. Gluing and all orientation extensions

We give the details relevant when $k>2$, as the local colour permutations need not be shifts in the initial names of the colours.

Use the translates of $L$ and their parameter tuples. As in P §7, overlaps consist of matched open intervals, with order preserved or reversed on each, and **one fixed permutation of the $k$ colours on each**. Indeed for an overlap point the two gaps cut out by the opposite chart parameters contain the same orbit over both parameter tuples: its own colour in either gap. The two orders on this orbit agree up to reversal by homogeneity on increasing pairs. After alignment every other point of one gap gives a cut on that dense orbit, so in the other gap it must be the very same real point by the cut description in §5. This works both ways. Each whole colour in the common gap is an orbit over the two tuples in either description, giving the fixed permutation. The no-doubled-end argument of P Lemma 4 uses only the availability of a supported motion moving an internal boundary to a point of its own colour in the interval, still valid.

P §8 now gives a connected second countable Hausdorff one-manifold $X$ without boundary by gluing the completed chart orders. The overlap proof of the cocycle and separation there uses only that internal boundaries are actual points omitted from the opposite chart, and no doubled end. Over each chart take $k$ sheets and identify them by the respective permutations on matched intervals. On triple overlaps these satisfy the cocycle condition since each colour occurs densely on every smaller open interval. This gives a $k$-sheeted cover $Y\to X$ with one selected lift for each real point of $M$, and the selected set dense in $Y$. The action of $G$ on the charts induces an action by homeomorphisms on this cover respecting the projection and the selection.

If $Y$ were disconnected, component membership of selected lifts would give a nontrivial proper invariant equivalence on $M$, since each component is open and contains infinitely many selected points. Thus the cover is connected. As $k>1$ the base is not a line, hence is a circle. Cutting the base circle and trivializing over the resulting interval, the end permutation must be a **single $k$-cycle** by connectedness. Label sheets around this cycle. The cover can therefore be written
$$
 \mathbb R/k\mathbb Z\longrightarrow\mathbb R/\mathbb Z.
$$
Write $D_*$ for the selected set in the upper circle. It is countable dense and no two of its distinct points differ by an integer.

For distinct selected points $s,u$, put
$$
 j(s,u)=\lfloor(u-s)\bmod k\rfloor\in\{0,\ldots,k-1\},
$$
using the representative in $[0,k)$. Define $P_k$ by preserving $j$ exactly and $P_k^\pm$ by also allowing $j\mapsto k-1-j$ simultaneously for all pairs.

Any element of $G$ lifts on the upper circle to a homeomorphism $H$ of $\mathbb R$ with
$$
 H(x+1)=H(x)+\epsilon,\qquad \epsilon\in\{1,-1\}.
$$
Indeed the difference is integer-valued by the projection, hence constant by continuity, and summing over $k$ steps gives $k$ or $-k$ by degree. Thus even for composite $k$ there is no additional multiplication of sector numbers by other units. It follows that $G\le P_k^\pm$.

Conversely every element of $P_k$ extends to an increasing cover motion as above. Anchor at a selected point and use the image as new origin. Write every other point as $a+j$ with $0<a<1$. Its sector $j$ is read from the anchor. For two such points $a+j,b+\ell$, the sector from the first to the second is $\ell-j$ modulo $k$ if $a<b$ and $\ell-j-1$ modulo $k$ if $a>b$. Thus the entire order of fractional coordinates is recovered, since $k\ge2$. Complete the resulting increasing matching of dense sets to the unit interval and repeat by integer translations. This also shows by dense-colour back-and-forth that any two choices of $D_*$ are isomorphic. Reflecting and applying the latter isomorphism realizes a reversing permutation, so $[P_k^\pm:P_k]=2$.

To verify $P_k\le G$, interpolate such an increasing lift $H$ with the identity by $H_t=(1-t)\operatorname{id}+tH$. All interpolants are increasing homeomorphisms with unit translation increment. The base projections of a moving finite list remain distinct, though the points need not be selected at intermediate times. Locally in time choose fixed chart sheets containing the respective moving points, over pairwise disjoint open intervals in the base. Subdivide time finitely so these choices work throughout each closed step, and at each internal subdivision point choose selected lifts in the intersections of the two adjacent neighborhoods, possible by density. Keep the prescribed endpoints. Within each step the corresponding selected points are in the same chart sheet, and so can be matched by §5 with support in the respective intervals. These intervals are disjoint for that step. Composition realizes the desired finite matching in $G$, giving inclusion by closedness. There are thus exactly the two subgroup possibilities, by index two.

Finally $(n+1)$-sets with one point designated have exactly $k^n$ orbits for $P_k$ by the anchor description and back-and-forth. Therefore for both groups
$$
 \frac{k^n}{2(n+1)}\le f(n+1)\le k^n ,
$$
so the ordinary root limit is $k$. This proves Theorem B.

For the corollary, $k=2$ is the local order. For $k=3$ the digraph with directed edges when $j=0$ determines the other sectors by reversal and nonadjacency. These are exactly the two asserted groups for $S(3)$, which are distinct even up to permutation isomorphism since reversal joins two ordered-pair orbits. Primitivity of the preserving group follows from Three §9, hence also for the larger group. The other nine groups have the rates given in Three §1, all strictly below three. Together the two theorems prove the corollary. $\square$
