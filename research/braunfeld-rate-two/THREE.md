# The sharp primitive orbit-growth barrier at three

Research draft. This is a proposed proof conditional on the earlier proposed arguments cited below; it is not externally verified.

## 1. Statement

For a permutation group $G$ on a **countably infinite** set $M$, write $f_G(n)$ for the number of orbits on unordered $n$-element sets.

**Theorem.** If $G$ is primitive, oligomorphic and closed, then, except for the following nine permutation-isomorphism types, there is a positive polynomial $p$ such that
$$
 f_G(n)\ \ge\ \frac{3^n}{p(n)}\qquad(n\ge 1):
 \tag{1}
$$

* the five highly homogeneous groups;
* the local order $\operatorname{Aut}(S(2))$ and its extension by reversal;
* the homogeneous binary branching leaf actions $\operatorname{Aut}(C)$ and $\operatorname{Aut}(D)$, rooted and unrooted.

The base three is optimal. In particular the only primitive lower root rates strictly below three are $1,2,\beta$ with $\beta=2.483\ldots$ the rooted binary tree rate, and all three are ordinary limits. We do not classify equality at **three**. For nonclosed groups apply the statement to the closure; the finite tuple orbits do not change.

This goes past the binary-tree base anticipated by [Simon, introduction](https://arxiv.org/pdf/1810.06531#page=1) in the polynomial-denominator formulation. We do not attribute a base-three conjecture to that source. For definitions, history and the nine examples see [P](PROOF.md) §§1 and 9, [Gap](GAP.md) §§1–2 and [Endpoint](ENDPOINT.md) §1. The further dependency is [Uniform](UNIFORM.md) §2. In particular we do not assume a general classification of small primitive groups, of Jordan groups, or of the nonprimitive spectrum.

Here is the change from Uniform. We only keep control of **realized positions** of infinite ordered fibres. At the resulting threshold the supported action on a fibre need not have an immediately recognizable low-arity profile. Instead we prove that it gives a supported **pair-homogeneous** region, possibly elsewhere. The argument uses a monadic-NIP lemma on transitive normal subgroups, followed by different localization arguments according as a fibre contains two disjoint copies of itself or not.

Call a group **small** if it fails (1) for every polynomial. By Gap §2 this property passes to finite parameter stabilizers, finite-index subgroups and induced actions on infinite invariant sets or quotients, including their closures. In particular, for a tuple $A$ with $k$ entries,
$$
 f_{G_A}(n)\le O_A((n+1)^k)f_G(n+k);
$$
a pointwise lower bound on the left would therefore give one on the original group for all sufficiently large sizes, and then all sizes by changing a constant. Smallness implies $\liminf f_G(n)^{1/n}\le3$, not necessarily strict inequality. The latter weak root bound alone passes through the same operations by shifting a witnessing subsequence **down** when naming points. Unless indicated we use real finite parameter tuples. We use the canonical relational language of finite tuple orbits, so invariance under a finite parameter stabilizer implies definability over that tuple. The canonical automorphism group is the closure. An action with the weak root bound has monadically NIP canonical theory, by the factorial lower bound of [Braunfeld–Laskowski, corrected Theorem 5.3](https://math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=24) as in P §2. We use no well-quasi-ordering implication from that source.

Write $G[X]$ for the group supported on $X$, fixing its exterior pointwise, also viewed as a permutation group on $X$. An infinite $X$ is a $k$-region if $G[X]$ is transitive on its $k$-element subsets. Pair homogeneity will always mean homogeneity on **unordered** pairs. A copy of a subset means an actual translate by the indicated ambient group.

## 2. Two tree counts and the pair-region conclusion

The following two families of finite rooted, non-plane trees both have growth strictly greater than three.

* Leaves have weight one, each internal node has two or three children and weight zero.
* Leaves have weight one; a unary internal node has weight one and a binary internal node weight zero. These are the only allowed arities.

In each case, with $a_n$ counting trees of weight $n$, one has $a_{n+m}\ge a_na_m/2$ by joining two subtrees, so the roots have a limit by superadditivity of $\log(a_n/2)$. For the first family the series $T(z)$ for nonempty trees satisfies
$$
 T=z+\tfrac12(T^2+T(z^2))+\tfrac16(T^3+3TT(z^2)+2T(z^3))
$$
by unordered pairs and triples. At $z=1/3$ the polynomial
$$
 z+\tfrac12(u^2+z^2)+\tfrac16(u^3+3uz^2+2z^3)-u
$$
is strictly positive for $u\ge0$, and still so just to the left. For example replace $u^3$ by its tangent at $2/3$; the resulting quadratic has negative discriminant. Since $T(z^i)\ge z^i$, the series cannot converge up to that neighborhood. The second family satisfies $T=z+zT+(T^2+T(z^2))/2$, already impossible for $z$ just below $1/3$ since $(1-z)^2<2z$. These are strict, all-sufficiently-large-size obstructions even to the weak root bound.

**Lemma 1.** Suppose $G$ is closed, primitive, small and not highly homogeneous. Suppose $B$ is a 2-region definable with finite parameters, and **every finite union of translates of $B$ is coinfinite**. Then $G$ is one of the two indicated tree groups.

**Proof.** The initial maximality and overlap argument of Gap Lemma 1 applies. To specify precisely the needed form: there are no nonidentity finitary permutations, nonempty intersections of 1-regions are infinite, and the existence of a $k$-region implies global $k$-set homogeneity. Consequently the possible degrees $k$ are bounded. A proper overlap (meeting without containment in either direction) of two $k$-regions, $k\ge2$, makes their union a $(k+1)$-region.

Maximize the degree among finite unions of translates of $B$ that are regions of degree at least two. The maximizing union $U$ is parameter-definable and coinfinite. Its translates are laminar, i.e. any two are disjoint or nested, by the proper overlap rule. Some translate is properly nested in $U$, since otherwise distinct translates partition the domain contrary to primitivity. Maximize the degree again among all regions inside $U$. A maximizer can be taken properly inside $U$ by using the nested translate. Its orbit $\mathcal L$ under the setwise stabilizer of $U$ is laminar. Every pair is contained in a member, and members separate each pair by pair homogeneity in $U$. The chain case is impossible by the initial-segment argument of Gap §3. Thus there are two disjoint members, and each member contains two disjoint members by pair coverage, laminarity and transport. In particular finite sets fit inside single members; also each point can be separated from any finite list of others by one member, as in Endpoint §2.

An unresolved triple, meaning one for which no member contains exactly two points, is impossible. Otherwise place the three points in disjoint members, one each. A member meeting two of these must contain both, hence also the third by the unresolved triple, and so it contains the entire third member. Now every member can host this pattern of three submembers by transport. Recursively place either two disjoint submembers or three in the indicated unresolved pattern, marking one point at each final leaf. The traces of $\mathcal L$ recover precisely the clusters of the prescribed tree: a trace meeting more than one child contains all the children, and otherwise we recurse. This gives all the first family of tree types over the finite parameters for $U$, impossible.

All finite trace trees are therefore binary, since a node with three or more maximal proper children would give an unresolved triple. Apply Uniform §2 beginning with the tournament argument. Failure of two-transitivity supported on the members gives at least half the Catalan count by an order up to reversal, still impossible here since its base is four. Two-transitivity gives every labelled binary matching by the induction there. The local consequences at the end of Endpoint §3 and its §§4–5 (compression, substitution, root slides and quartet moves) now give exactly the asserted global alternatives. No further numerical hypothesis is used in those steps. $\square$

## 3. A finite-label lemma

**Lemma 2.** Let $P$ be an oligomorphic permutation group whose canonical theory is monadically NIP, and $N\triangleleft P$ transitive on the points. Then $N$ has only finitely many orbits on pairs. In fact this holds on ordered pairs, without closedness.

**Proof.** Write $c(x,y)$ for the $N$-orbit label on ordered pairs. Equality of the labels is a $P$-invariant equivalence on pairs, hence definable without parameters. Regard the labels as imaginaries. Any matching of finite lists of labels by $P$ can be made fixing **any one specified real point**, by composing with $N$. This property passes to the monster in terms of types: two finite lists of labels of the same type have the same type over any one real point. Indeed in the countable model the two lists are matched by $P$ (use the canonical orbit structure and density in its automorphism group); the implication is first-order for each list length by oligomorphicity.

Suppose there are infinitely many labels. Each occurs with any prescribed first coordinate $x_0$, by transitivity. Work in a sufficiently saturated homogeneous monster. By Ramsey and compactness take $(y_i:i\in\mathbb Q)$ indiscernible over $x_0$ with $c_i=c(x_0,y_i)$ all distinct. By the preceding observation the $c_i$ are indiscernible over the real point $y_0$. Take an automorphism $\sigma$ fixing $y_0$ and sending $c_i$ to $c_{i+1}$, and put $x_m=\sigma^m x_0$. Then $c(x_m,y_0)=c_m$.

We use the prohibition of precoding from [Braunfeld–Laskowski, corrigenda, Definition 1.6 and Lemma 1.7](https://math.umd.edu/~laskow/Pubs/Corrigenda.pdf#page=2), in **real tuples** with a **single real** witness.

* Suppose some positive integer $m$ has $c(x_m,y_j)\ne c_m$ for infinitely many negative integers $j$. Use the indiscernible sequence of pairs $(x_0,y_i)$ restricted to indices consisting of those $j$, then $0,1/2,m$, then an increasing infinite tail above $m$. Reindex by the integers so the three specified terms are at $-1,0,1$. Test on terms at indices $s,t$ whether $c(u,y_s)=c(x_0,y_t)$, using here the original rational subscripts. The point $u=x_m$ witnesses the test at $s=0,t=m$; it fails for every earlier first index and for every later second index. This is Lemma 1.7(2).
* Otherwise $c(x_m,y_j)=c_m$ for each positive integer $m$ and all sufficiently negative integers $j$ depending on $m$. Make a finite array of arbitrary size $k$. Use $x_k,\ldots,x_1$ in that order for the rows, and $k$ very negative strictly increasing integers $j$ for the columns, represented by $(x_0,y_j)$. Test $c(x_i,u)=c(x_0,y_j)$. For row $i$ and column $j$ take
$$
 u=\sigma^i y_{j-i}.
$$
The test holds, and it fails for every later column by distinctness of labels. At any earlier row $i'>i$ we have
$$
 c(x_{i'},u)=\sigma^i c(x_{i'-i},y_{j-i})=c_{i'}\ne c_j,
$$
by taking the columns sufficiently negative for all the finitely many requirements. Pad row and column data to common tuple length. Compactness gives exactly Lemma 1.7(1), with the rows at negative indices and columns at positive ones.

Both cases contradict monadic NIP. All the tests compare labels by the definable equivalence on real pairs, not by a predicate expansion on imaginary elements. $\square$

## 4. Pair homogeneity for a transitive normal subgroup

Here and below a set is a **module** of a simple graph if each point off the set is adjacent to all of it or to none of it. A subset with a transitive supported action is a module for every invariant graph.

**Lemma 3.** Let $P$ be primitive with $\liminf f_P(n)^{1/n}\le3$. If it has a proper nonsingleton subset $T$ with a transitive supported action, it is pair homogeneous.

**Proof.** Otherwise fix a nonconstant invariant graph. The graph on $T$ is not constant: if it were, the points of $T$ would be twins (same adjacencies off the pair), and the twin equivalence would be universal by primitivity, making the graph constant.

We obtain a proper nonsingleton module $K$ which has no proper overlap with any module. If possible take $T$ itself. If a module $V$ properly overlaps $T$, all edges between the three pieces $V\setminus T,T\cap V,T\setminus V$ have one common colour $q$ (using adjacency and nonadjacency as the two colours), directly by the two module conditions. Thus the graph of colour $1-q$ on $T$ is disconnected, and the other colour is connected there. The same $q$ must work for every such overlap. Let $K$ be one component of the disconnected colour on $T$. It is nonsingleton by nonconstancy and transitivity and is itself a module. A module crossing $T$ cuts $T$ into unions of components. A module inside $T$ cannot properly overlap $K$: each remaining vertex of $K$ would see the intersection just as it sees a point of the module outside $K$, namely in colour $q$, contradicting connectedness of $K$ in colour $1-q$. This proves the assertion.

The translates of $K$ form a laminar family. Every finite set fits into one member by primitivity: incidence components cover in one connected component, and a finite connected union is contained in a single member. The relation of being inseparable by memberships is equality by primitivity.

There are disjoint members. Otherwise the family is a chain. If $K\ne T$, distinct components inside $T$ are already disjoint translates by transitivity supported on $T$. If $K=T$, the initial segments of the chain give high homogeneity as in Gap §3: order points by which is included first, and match finite lists from the right by supported transitivity on initial segments avoiding the already fixed suffix. Either way a chain is impossible. By laminarity and transport, every member now contains two disjoint members.

Write $x\preceq y$ if every member containing $x$ contains $y$. If $x\prec y$ strictly, choose a member containing both and a smaller one containing $y$ but not $x$. Every point in the latter is strictly above $x$ by laminarity. This pattern is available within any member by transport. Realize all trees of the second family in §2: at a binary node take disjoint members, at a unary node mark $x$ and put the child in the smaller member above $x$, and at a leaf mark one point. The nonempty traces are exactly the vertex clusters, including the node's own point for unary nodes and leaves. Indeed any trace containing a unary mark includes everything below it; the binary split follows by laminarity. Conversely every cluster is a trace by construction. This contradicts the second tree count.

Thus any two distinct points lie in disjoint members, by separation in both directions and laminarity. Both adjacency and nonadjacency occur between such disjoint members, since the members are modules and both pair colours occur. These patterns occur inside any member, by finite-set containment, laminarity and transport. We can see both colours also between **three** pairwise disjoint members, all pairs in the prescribed colour, by splitting one of two such members again in that colour. Recursively realize each tree in the first family in §2, prescribing one root colour and alternating the colours of the successive internal nodes, using that colour on the cross pairs of children. The induced graph recovers the tree: at a node with cross nonedges, the children are precisely the connected components since each nonsingleton child has all cross edges at its own root. For cross edges take the complement. This contradicts the first tree count. $\square$

**Lemma 4.** Let $P$ be oligomorphic and pair homogeneous with lower root rate at most three, and $N\triangleleft P$ transitive. Suppose $N$ has a proper nonsingleton subset with transitive supported action. Then $N$ is pair homogeneous.

**Proof.** By §1 and Lemma 2 the kernel $P_0$ of the action of $P$ on the unordered $N$-pair labels has finite index. It contains $N$ and is primitive. Indeed any nontrivial proper $P_0$-congruence has only finitely many $P$-translates, all $P_0$-invariant. If it has finite index their intersection is a nontrivial proper $P$-congruence. If it has infinite index, some pair is separated by all translates: apply Neumann's lemma to move the finitely many classes containing a fixed point off themselves, acting by $P_0$ on the disjoint union of the quotient sets. Each class has infinite orbit by transitivity. But some pair is not separated by all translates, contradicting pair homogeneity of $P$. Lemma 3 applies to $P_0$, which still has lower root rate at most three, so all pairs have one $N$-label. $\square$

## 5. The ordered fibre bound

From now on let $G$ be closed, primitive, small and not highly homogeneous. We shall use the **finite-chart rule** of Gap §2 with this new meaning of small. Namely, if no chart has infinite fibres then $G$ is one of the two local-order actions. This is the indicated application of P §§2–3, 5–9. The only growth contradictions needed there are factorial lower bounds and three independent dense colours over a fixed finite tuple, the latter giving at least $3^n$ orbits over that tuple, which contradicts our smallness by §1. Thus the strict comparison with three in Gap can be replaced by failure of (1).

Suppose we have a chart $\pi:D\to V$, a definable quotient of a transitive real orbit over a real finite tuple $A$ onto an infinite linear order, with infinite fibres. The order is dense without endpoints by transitivity and oligomorphicity. Fix $v\in V$ and write $F=\pi^{-1}(v)$, $H=G[F]$. The fibre is definable over $A$ and one representative of $v$. It has infinitely many disjoint translates, the other fibres.

**Lemma 5.** $H$ is transitive, closed and oligomorphic on $F$, with
$$
 A_H(1/3):=\sum_{r\ge1} f_H(r)3^{-r}\le1.
 \tag{2}
$$
For any fixed finite list of arities its tuple-orbit partitions on $F$ are induced by the group fixing $A$ and a sufficiently large finite exterior tuple $C$ pointwise and preserving $F$ setwise.

**Proof.** Recall that compositions with two possible labels at **every** positive size give precisely $2\cdot3^{n-1}$ words of total weight $n$ (choose ordered cuts in a line of $n$ points and a bit for each resulting part). These many orbits over any fixed finite tuple are impossible. Let $T$ be any real finite tuple containing $A$.

We claim that adding a single real $e$ to $T$ cannot newly fix an **actual position** $w$ except $\pi(e)$ when defined. We make no such assertion about unrealized cuts. Otherwise let $I$ be the infinite orbit of $w$ over $T$. Transport $w$ by the stabilizer of $T$ to obtain an equivariant surjection $s:O\to I$ from the orbit $O$ of $e$. If $O$ is disjoint from $\pi^{-1}(I)$, we again have two labels at **every** size. At a position $u\in I$, take either $r$ ordinary points in its fibre, or one marker from $s^{-1}(u)$ and $r-1$ ordinary points. From the set over $T$ read the positions using $\pi$ and $s$, and detect markers by membership in $O$. Even singleton parts allow both choices. This is impossible.

Otherwise $\pi(O)=I$; put $x=\pi(e)$. If $w\ne x$ and $w$ were fixed over $T,x$, transport would give an equivariant function $I\to I$ sending $x$ to $w$. It moves **every** position in the same strict direction by transitivity and order preservation. Iterating gives infinitely many distinct positions fixed over $T,x$, impossible by oligomorphicity. Thus $w$ has infinite orbit over $T,x$, since any finite orbit in an order is pointwise fixed. Repeat the marker argument over $T,x$: now $\pi$ sends the orbit of $e$ to $x$, outside the new orbit of $w$. This proves the claim. There were no fixed positions over $A$ alone, so over $A,C$ with $C$ disjoint from $F$ the orbit of $v$ remains infinite.

Let $H_C$ be the induced group on $F$ in the last assertion. Each $H_C$-type of $r$-sets gives a possible label at every position in the orbit of $v$ over $A,C$ by transporting that orbit of sets. Labels can be selected independently: these are just selections of subsets of disjoint fibres, and a global matching over the parameters must send each part to its counterpart. As in Gap §2, every truncation satisfies
$$
 \sum_{r=1}^R f_{H_C}(r)3^{-r}\le1 .
$$
Indeed otherwise choose $\theta>3$ still giving sum greater than one at $1/\theta$ and use the word recurrence to get a lower bound $\mathrm{const}\cdot\theta^n$ by induction. Also $H_C$ is transitive: if not, choose an infinite orbit and one further point; the count chosen from the infinite orbit distinguishes two possibilities at every part size, impossible by the exact two-label count above.

The bounded tuple partitions stabilize exactly as in Gap Lemma 2: for each $r$ there are at most $r!3^r$ orbits of injective tuples. Enlarge $C$ to attain the maximum on each requested arity. The stabilized matchings extend one point at a time in either direction using the next arity. Back-and-forth and extension by identity off $F$ give elements of $G$, as every finite test including exterior points is covered by a sufficiently large $C$. Conversely $A$ is exterior by transitivity on $D$, so $G[F]$ acts inside every $H_C$. Closedness is immediate. This proves the lemma. $\square$

## 6. Localizing pair homogeneity

We record a step used twice. All groups mentioned here can be taken as actual permutation groups; Lemmas 2–4 do not require closedness.

**Lemma 6.** Let $U\subseteq M$ be infinite and $P\le G$ preserve $U$ setwise. Assume that its action on $U$ is oligomorphic of lower root rate at most three. Let $Y\subseteq U$ be infinite with $G[Y]\le P$ transitive on $Y$. Suppose that

1. all pairs in $Y$ lie in one $P$-orbit, and
2. either some $P$-translate of $Y$ properly overlaps $Y$, or $Y$ contains a proper nonsingleton $Z$ with $G[Z]$ transitive there.

Then there is a 2-region $B$ with $Y\subseteq B\subseteq U$. It is a class of a $P$-invariant equivalence on $U$.

**Proof.** Join two distinct points of $U$ if some $P$-translate $Y'$ of $Y$ contains both. Each $Y'$ is a clique, and a module by the transitive action of $G[Y']$ supported there. The endpoints of every edge thus have equal closed neighborhoods. Every connected component is a clique. In the component $B$ containing $Y$, any pair can consequently be moved into $Y$ by $P$, necessarily preserving $B$ in doing so. By (1) the group $P_B$ induced on $B$ by the setwise stabilizer in $P$ is pair homogeneous. This group is oligomorphic with the weak growth bound by naming one point to specify $B$.

In $P_B$ use the subgroup generated by the $G[Y']$ for all $Y'$ lying in $B$, restricted to $B$. It is normal by conjugation and transitive by connectivity. It has a proper nonsingleton region of transitive support: $Y$ itself if $B$ is larger, and otherwise $Z$ by (2), as then no translate can properly overlap $Y$. Lemma 4 gives pair homogeneity of the generated subgroup. Every factor is supported inside $B$, hence so is every finite product; thus $B$ is a 2-region. $\square$

We will use two definability observations. If $U$ is parameter-definable and $P$ is its whole setwise stabilizer, then $B$ is parameter-definable in the original structure by naming one more point, since the equivalence above is invariant over parameters defining $U$. If $U=F$ and $P=G[F]$, any invariant equivalence on $F$ is again parameter-definable there **in the original structure**, by Lemma 5 for pairs and a defining tuple for $F$. Thus its classes are obtained by naming one additional point.

## 7. When $F$ contains no two disjoint copies

Here and below a copy means a $G$-translate of $F$. Every copy is a 1-region. If $F$ contains no two disjoint copies, each copy meets at most $d+1$ members of any disjoint family of copies, where $d$ is the length of a real defining tuple for $F$. Indeed apart from the at most $d$ members meeting the translated tuple, the support on each member preserves the given copy. By transitivity it must be contained in it or disjoint. Consequently **every finite union of copies is coinfinite**, by using the infinitely many disjoint fibres.

The group $G$ is pair homogeneous by Lemma 3. Let $N$ be the abstract subgroup generated by the supports $G[Y]$ on all copies $Y$. It is normal and transitive: its orbits give a nontrivial-motion invariant partition, necessarily universal by primitivity. It is pair homogeneous by Lemma 4 using $F$.

Take representatives of the finitely many $H$-orbits on pairs in $F$. By $N$-pair homogeneity we can move them each to the first representative by **finite products** of the indicated supports. Form $U$ as the union of $F$ with the finitely many copies used in these products. All pairs in $F$ now belong to one orbit under the setwise stabilizer of $U$, since the products and $H$ are supported inside $U$.

If $F$ has no proper subcopy, some copy $V$ properly overlaps $F$, as otherwise the copies would partition $M$. Include this $V$ in $U$. An element of $G[V]$ moving a point of $V\cap F$ into $V\setminus F$ fixes $F\setminus V$ pointwise; its image of $F$ properly overlaps $F$. Thus either there is a proper subcopy or there is such an overlap within the orbit under the setwise stabilizer of $U$. This stabilizer induces an oligomorphic action with the weak root bound on $U$, since $U$ is defined by finitely many parameters.

Apply Lemma 6 with $Y=F$ to get a parameter-definable 2-region $B\subseteq U$. Every finite union of translates of $B$ lies in a finite union of copies, hence is coinfinite. Lemma 1 proves the theorem in this case. In particular we have **not** inferred disjoint translates of $B$ merely from those of $F$.

## 8. When $F$ contains two disjoint copies

Every copy now contains arbitrarily many disjoint subcopies by recursion. For each copy $X$ define a preorder on it by
$$
 x\preceq_X y\quad\Longleftrightarrow\quad
 \text{every copy contained in }X\text{ and containing }x\text{ also contains }y.
$$
These preorders are transported by $G$ and each is invariant under $G[X]$.

### No strict part

If there is a strict comparison in $F$, every $x\in F$ has a strict successor by transitivity. In any subcopy $Y$, start with $x\in Y$ and such a successor $y$ in the **ambient** preorder of $F$. Necessarily $y\in Y$. Take a subcopy $Z$ of $F$ containing $y$ and excluding $x$. Since $G[Z]$ preserves the ambient preorder, is transitive on $Z$ and fixes $x$, **all** its points are strictly above $x$ and hence $Z\subseteq Y$.

Now the ambient preorder realizes all finite rooted forests ordered by ancestry. For the roots use disjoint copies. Inside one choose the root $x$ and the copy above it as just proved, and realize all the children in disjoint subcopies there. Points of disjoint copies are incomparable, and the construction continues with the same ambient preorder. Thus $f_H(r)$ dominates the number of unlabelled rooted forests on $r$ vertices. The first seven nonempty counts are
$$
 1,2,4,9,20,48,115.
$$
For verification, with $b_0=1$ a rooted tree on $i$ vertices has $b_{i-1}$ choices by deleting its root, so $b_r$ is the coefficient of $z^r$ in $\prod_{i=1}^r(1-z^i)^{-b_{i-1}}$. These seven terms alone give $\sum_{r=1}^7 b_r/3^r>1$, contradicting (2).

Consequently the preorder on every copy $X$ is an equivalence $E_X$. The partition has infinitely many classes since each subcopy is a union of classes and there are arbitrarily many disjoint subcopies.

### Nonsingleton classes

Suppose first the classes are nonsingletons. Their sizes are all equal across all copies by transitivity and transport. If infinite, the action of $G[X]$ on one class by its setwise stabilizer is pair homogeneous. Otherwise there are at least two orbits on triples too, by monotonicity of the profile on an infinite set (Gap §2). Record the multiset of occupied class types, transporting subset types from one class by $G[X]$. Every multiset occurs by independent **selection** in distinct classes, without assuming independent group actions on classes. Considering only classes occupied by one, two or three points gives
$$
 1+A_H(1/3)\ \ge\
 (1-1/3)^{-1}(1-1/9)^{-2}(1-1/27)^{-2}>2 ,
$$
again contradicting (2).

For every subcopy $Y\subseteq X$,
$$
 E_Y=E_X\!\upharpoonright Y .
 \tag{3}
$$
The restriction refines $E_Y$ by definition, with whole classes since $Y$ is a union of $E_X$-classes. It is invariant under $G[Y]$. For finite classes equality follows by the common size. For infinite ones it follows from pair homogeneity on each $E_Y$-class just proved, since no restricted class is a singleton.

Fix a class $B$ of $E_F$. There is a decreasing sequence $F=X_0\supseteq X_1\supseteq\cdots$ of copies with intersection precisely $B$. Indeed enumerate the unwanted points; if the next is still present, use (3) and the defining preorder in the current copy to find a subcopy containing a fixed member of $B$ but not the unwanted point. It contains all of $B$.

The induced actions on $B$ of the setwise stabilizers of $B$ in $G[X_i]$ decrease. They are transitive, and pair homogeneous when $B$ is infinite. Their numbers of orbits on injective $r$-tuples are bounded by $r!3^r$: by (3) any matching taking one point of $B$ into $B$ preserves its class, and the ambient supported actions are copies of $H$. Thus the partitions stabilize in each arity. The same back-and-forth as in Lemma 5 yields the stabilized matchings supported on $B$: extend using stabilization one arity higher, then use that any finite exterior tuple is eventually off $X_i$ to check membership after extension by identity. For finite $B$ one can simply use stabilization through its size. A finite nonsingleton $B$ is therefore impossible by absence of nonidentity finitary permutations. An infinite $B$ is a 2-region. It is parameter-definable by the last observation of §6, and has infinitely many disjoint translates since $B\subseteq F$. In this last implication one can choose pairwise disjoint translates of $F$ themselves; to use Lemma 1 for $B$ we give the precise reduction below.

**Disjoint-translate version of Lemma 1.** If a parameter-definable 2-region $B$ has infinitely many disjoint translates, the same conclusion holds. When there is no properly nested translate of $B$, any finite union of translates is coinfinite by the defining-tuple argument of §7, and Lemma 1 applies as stated. Otherwise take $U=B$ directly in its proof: all that was needed for the second maximization was a parameter-definable coinfinite 2-region $U$ containing a proper translate of itself. This proves the required conclusion in the nonsingleton case.

### Singleton classes

In this case any point of a copy can be enclosed in a subcopy avoiding any given finite set of other points, by successive restriction using the intrinsic preorder in each copy. We claim that two distinct points $x,y$ of any copy $X$ can be enclosed in **disjoint** subcopies of $X$.

Indeed the orbit of $y$ under $G[X]$ fixing $x$ is infinite, since a subcopy containing $y$ and avoiding $x$ has transitive support. Enclose $x$ in a subcopy $W$ avoiding $d+1$ distinct points of this orbit, where $d$ is the fixed length of a defining tuple. Some avoided point is off a defining tuple for $W$. Transport by an element of $G[X]$ fixing $x$ to arrange this for $y$ itself. Now enclose $y$ in a subcopy avoiding the entire transported tuple. Its supported group preserves the transported $W$, so transitivity and exclusion of $y$ from that set give disjointness.

Colour pairs in $F$ by their $H$-orbits. Choose a subcopy $Y$ of $F$ minimizing the number of **ambient** colours realized on its pairs. Every subcopy inside $Y$ realizes the same colour set. If there are at least two colours, within any such subcopy take a pair of either specified colour, and enclose its points in disjoint subcopies. The colour is constant across the two subcopies by their transitive supports inside $H$. As in Lemma 3 we can therefore realize all the first tree family of §2 by recursive substitutions using just the chosen two colours, contradicting (2) since their base exceeds three.

Thus all pairs of $Y$ have one ambient colour. Apply Lemma 6 to $U=F$, $P=G[F]$, with this $Y$. The weak growth bound follows from (2), and $Y$ contains proper subcopies. We get a 2-region $B\subseteq F$ parameter-definable as in §6. It has infinitely many disjoint translates, so the disjoint-translate version of Lemma 1 finishes the proof.

## 9. Sharpness

Use the standard three-sector circular construction (compare [$S(3)$ in Nguyen Van Thé](https://www.impan.pl/shop/publication/transaction/download/product/89133#page=24)). On a circle of circumference three take a countable dense set $M$ with no two distinct points differing by an integer. Take the permutations of $M$ induced by orientation-preserving homeomorphisms commuting with translation by one and preserving $M$ setwise, and close this group. Pointwise closure does not change finite tuple orbits.

Cut at a fixed point of $M$, using that point as coordinate zero. All other points have coordinates $u+j$ with $0<u<1$ and $j=0,1,2$. The three colours $j$ are dense in the $u$-order and the projected coordinates are distinct. Over the fixed point one can make exactly the increasing colour-preserving finite matchings: use back-and-forth on the dense colours, extend to the interval by completion and repeat on the other two intervals. The same argument comparing two choices of origin gives point transitivity. Thus the group is oligomorphic, and $(n+1)$-sets with a designated member have exactly $3^n$ orbits, giving
$$
 \frac{3^n}{n+1}\ \le\ f(n+1)\ \le\ 3^n .
$$
There are two unordered pair orbits, the arcs with shorter distance less than one and those with shorter distance greater than one. Each gives a connected graph: short steps suffice in the first, and in the second any two sufficiently close points have a common neighbor by density. Hence any invariant equivalence relating two distinct points is universal. This proves primitivity and optimality of (1). $\square$
