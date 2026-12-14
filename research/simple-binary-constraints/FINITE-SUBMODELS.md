# Exponential finite submodels for binary simple homogeneous structures

Research manuscript, 14 December 2026. A complete argument is given below; it has not been independently refereed. See [source and scope notes](PRIOR-ART.md).

## 1. The result

Let $M$ be a countably infinite homogeneous structure in a finite relational language of arity at most two, with simple theory. Here homogeneity is for induced substructures, and simplicity is in the model-theoretic sense.

**Theorem.** For a constant $C_M$ and every positive integer $k$, there is a finite induced $F\subset M$ of size at most $C_M^k$ such that, for every $B\subseteq F$ with $|B|\le k$, every real singleton type over $B$ realized in $M$ is realized in $F$. Types here are taken in the ambient structure. In particular $M$ has the **finite submodel property**: every sentence true in $M$ is true in some finite induced substructure.

This answers the finite-submodel question in [K, Introduction, printed p. 3]. Koponen there points to the probabilistic model of extension axioms and the difficulty of crossing equivalence relations. Earlier work includes the stable case, the random-structure cases and finite-submodel results under additional independence hypotheses; compare [K, Introduction and Fact 2.5] and [I]. We use the coordinatization recalled in [K, §3]. We do not assume that coordinate sets are nested or that higher amalgamation axioms hold. The main additional ingredients are the two strong-type observations in §2 and sampling by conditional labels on **all** old coordinates, including auxiliary ones. The proof is not a claim about arbitrary simple theories or higher arities.

## 2. Two strong-type observations

Work in a saturated homogeneous monster of the theory, with imaginaries. Write $\bar A=\operatorname{acl}^{\rm eq}(A)$, call a type over $\bar A$ a strong type over $A$, and denote nonforking by $\perp$. Unless otherwise stated, parameter sets are finite and may include imaginaries. All real tuples have finite length. We use these standard inputs as in [K, §§2–3]:

* We have $\omega$-categoricity and quantifier elimination on real tuples. For bounded tuple lengths and finitely many sorts there are finitely many types, and over the algebraic closure of a finite set only finitely many tuple types in any fixed list of sorts [K, Fact 2.1]. These bounds are uniform when the parameters also have bounded length and use finitely many sorts. Algebraic closure on any fixed finite collection of sorts is finite on finite sets.
* The theory is supersimple of finite SU-rank, with trivial dependence [K, Fact 2.4]: if a tuple is independent over $A$ from each of a family of tuples, it is independent over $A$ from their union. We use extension, symmetry, transitivity, base monotonicity and invariance of independence under algebraic closure.
* In the independence theorem [K, §2.3], for $B\perp_A D$, nonforking types over $\bar A B$ and $\bar A D$ agreeing on $\bar A$ have a common realization independent of $BD$ over $A$. The types may specify the full strong types over $AB$ and $AD$ by using $\overline{AB},\overline{AD}$ as parameter sides. Indeed these sides remain independent over $A$ and the usual theorem over an algebraically closed base applies. Equivalently, for fixed finite tuples these strong types are isolated over finite portions of the closures; use the finite-set version on enlarged sides and keep nonforking. Iteration gives amalgamation over any finite independent list of sides with types agreeing over $\bar A$, each nonforking over $A$.

**Lemma 1 (strong-type upgrade).** Suppose $B$ is a finite **real** set, $A\subseteq\bar B$, and $x,y$ are real tuples with
$$
x\equiv_B y,\qquad x\equiv_{\bar A} y,\qquad x\perp_A B.
$$
Then $x\equiv_{\bar B} y$.

**Proof.** First suppose $x\perp_A y$. Arbitrarily long finite independent lists $x_1,\ldots,x_m$ exist over $A$ with
$$
(x_i,x_j)\equiv_{\bar A}(x,y)\qquad (i<j).
$$
Start with $x_1=x$; to append a term, transport the type of $y$ over $\bar A x$ to each earlier term by automorphisms fixing $\bar A$ and apply the iterated independence theorem. Next, with $b$ enumerating $B$, transport the type of $b$ over $\bar A x$ to each $x_i$. These types also agree on $\bar A$ and do not fork over $A$. Amalgamate them and carry the resulting copy of $b$ back to $b$ by an automorphism over $\bar A$. Now each list member has the type of $x$ over $B$, and each forward pair has the type of $(x,y)$ over $\bar A$.

For $m$ large, two list members have the same strong type over $B$. Their forward pair has the type of $(x,y)$ over $B$: by binarity and quantifier elimination, the two individual types over $B$ and their pair type over the empty set suffice. Equality of strong types over $B$ is preserved by every automorphism fixing $B$ pointwise, so $x\equiv_{\bar B}y$. For the general case take $z\equiv_{\bar B}x$ independent of $xy$ over $\bar B$. Then $z\perp_A Bxy$, so the independent case applies to $x,z$ and $z,y$. $\square$

**Lemma 2 (joining labels).** For a real tuple $x\perp_A D$, its strong type over $AD$ is determined, among such independent tuples, by its strong type over $A$ and its strong types over $Ae$ for individual $e\in D$.

**Proof.** Let $x,y$ have matching listed types and both be independent of $D$ over $A$. For $D$ empty there is nothing to prove. We can assume $x\perp_{AD}y$, by taking a third tuple of the strong type of $x$ over $AD$ independent of both over $AD$ and comparing twice. Then $x\perp_{Ae}y$ for each $e\in D$, by transitivity and base monotonicity.

For each $e$ choose a finite real tuple coding $Ae$ (each imaginary is a definable image of some finite real tuple). By extension we may first choose it independent of $x$ over $Ae$. Transport its type over $\overline{Ae}\,x$ to $y$ by an automorphism over $\overline{Ae}$, since $x\equiv_{\overline{Ae}}y$. By the independence theorem over $Ae$ the two prescriptions have a common realization $b_e$, still coding $Ae$, independent of $xy$ over $Ae$, and with $x\equiv_{b_e}y$.

The tuples $b_e$ may be chosen separately: no mutual requirements are imposed. By transitivity $x\perp_A b_e$ and $y\perp_A b_e$. Trivial dependence gives the same for their concatenation $b$. Binarity and quantifier elimination give $x\equiv_b y$. Lemma 1 applies as $A\subseteq\bar b$, yielding $x\equiv_{\bar b}y$. Since $\overline{AD}\subseteq\bar b$, the claim follows. $\square$

## 3. Coordinates and witnesses

We detail the version of the coordinatization used here. Take $U$ to be the real domain in [K, Assumption 3.3]. The coordinate set $C_r$ uses finitely many imaginary sorts. For real or coordinate tuples $a$, the coordinates are the finite set $\operatorname{acl}^{\rm eq}(a)\cap C_r$. We drop any globally algebraic coordinates, and identify interalgebraic coordinates, calling an equivalence class a **node**. In formulas about types we may choose any one representative per node; algebraic closures and strong types do not depend on that choice. Partially order nodes by $u\le v$ if a representative of $u$ lies in the algebraic closure of one of $v$. Denote by $D(a)$ the nodes of the coordinates of $a$. The facts we use, from [K, Fact 3.5 and Lemma 3.7], are
$$
\begin{gathered}
D(ab)=D(a)\cup D(b),\qquad \bar a=\overline{D(a)},\\
a\perp_c b\quad\Longleftrightarrow\quad D(a)\cap D(b)\subseteq D(c).
\end{gathered} \tag{1}
$$
Here $a,b,c$ consist of real elements or coordinates. The same notation applies to sets of nodes by representatives. For a node $u$, $D(u)$ is its principal downset; write $P(u)=D(u)\setminus\{u\}$ for its strict predecessors. If $T$ is a finite downset then $D(T)=T$. A node is not algebraic over its strict predecessors, by (1) and additivity of $D$. Principal downsets have bounded size and the order has bounded height, by finite sorts and $\omega$-categoricity.

For each of the finitely many coordinate sorts fix a presentation by a definable quotient of a finite real power or definable subset thereof. A **witness** for a node consists of a real tuple $x$ and a tag specifying such a quotient map, with image a representative of the node. We use the same tag when transporting witnesses by automorphisms. Fix an integer $b\ge1$ bounding all of
$$
|D(u)|,\qquad |D(x)|,\qquad |D(a)|
$$
for one node $u$, one real witness tuple $x$, and one real element $a$. Such a bound exists by (1) and the finite choices of lengths. The extra nodes in $D(x)$ outside $D(u)$ need not be empty.

## 4. Sampling one witness

Let $E$ be a finite downset, $P\subseteq E$ a downset of size at most $b$, and $p$ a strong type of a tagged real witness over $P$. We describe a law for a real tuple $x$ realizing $p$, independent of $E$ over $P$. Only its strong type over $E$ is randomly sampled; any realization can then be used. The law has a uniform local bound and a conditional independence property.

For each $u\in E\setminus P$, in a linear extension of the node order, sample the label
$$
\operatorname{tp}(x/\overline{P u}).
$$
Use an independent random seed at each node to choose uniformly among the labels that extend $p$, do not fork over $P$, and agree with all already specified labels on the strict predecessors of $u$. Here $\overline{P u}$ contains those predecessor closures, so agreement is checked by restriction. The number of choices is bounded by a constant $L\ge 2$, independent of $E$: the tag, tuple length and sorts are bounded, and so is $|P|$.

We verify this rule. Suppose the processed downset including $P$ is $R$, and the earlier labels are realized by $x_0\perp_P R$. There is at least one choice at $u$, by nonforking extension. For any allowed choice, its realization and $x_0$ have the same strong type over $P\cup P(u)$ by Lemma 2 with common base $P$. By (1), $R$ and $u$ are independent over $P\cup P(u)$. Both prescribed types are nonforking over this common base, so the independence theorem combines the strong types on the two sides, still nonforking over the common base and hence over $P$ by transitivity. This proves realizability at every step. Lemma 2 also gives uniqueness of the resulting strong type over the processed downset from the labels.

Two consequences will be used repeatedly:

1. For $P\subseteq E_0\subseteq E$ downsets, the labels on $E_0$ are obtained by the same rule run on $E_0$ alone. They are equivalent information to the sampled strong type over $E_0$. Any specified nonforking extension of $p$ there has probability at least $L^{-|E_0\setminus P|}$.
2. Conditional on this restriction to $E_0$, for downsets $E_i\subseteq E$ containing $E_0$ with the increments $E_i\setminus E_0$ pairwise disjoint, the sampled restrictions to the $E_i$ are independent. Any specified nonforking extension from $E_0$ to $E_i$ has conditional probability at least $L^{-|E_i\setminus E_0|}$. Indeed each choice uses only the predecessor labels and its fresh seed. One may fix the order and a listing of each finite choice set in advance, given the old parameter configuration, so disjoint increments have disjoint remaining seeds.

Set $\delta=L^{-b}$. We stress that the labels here refer to the **real tuple** $x$, not just its imaginary image.

## 5. The finite construction

Fix $k$, put $m=b(k+1)$, and let $n$ be a large integer. We create a finite **active** downset of nodes, starting empty, with a tagged real witness $x_u$ for each active $u$. For a set $T$ of active nodes let $B_T$ be the real tuple concatenating their witnesses in creation order. Thus $T\subseteq D(B_T)$; in general equality need not hold. The coordinates of a witness outside the principal downset of its marked node are not made active.

A request $(P,p)$ consists of an active downset $P$ of size at most $b$ and a strong type $p$ over $P$ of a tagged real witness whose marked node has **exactly** $P$ as its strict predecessors. This condition can be checked on any realization of $p$, since automorphisms over $\bar P$ fix those predecessors. Process requests by increasing height of the new node, taking the height of a minimal node to be one and otherwise one plus the maximum height in $P$. At each height take every possible such request on the active lower levels, in any fixed order, and for each request create $m+1$ consecutive **blocks** of $n$ witness tuples each. Go up to the height bound of §3. In particular every request on the final active set has been processed, since only lower nodes can belong to its predecessor set.

Each individual creation samples a fresh tagged witness of $p$ by §4 with
$$
E=D(B_{\rm old}),
$$
the downset of coordinates of **all** earlier witnesses, not just the active nodes. Here $P\subseteq E$. By (1) the sampled witness is independent over $P$ of all earlier real witnesses. If $u$ is its marked node, then
$$
D(x_u)\cap D(B_{\rm old})=P. \tag{2}
$$
Indeed the intersection is contained in $D(P)=P$ by (1) and contains $P$ by the witness condition. In particular $u$ is fresh. Make $u$ active. The active set remains a downset. Formula (2) also ensures that no extra coordinate of any witness ever becomes active: it is not an earlier active node outside $P$, and cannot be a later fresh node.

The experiment can be run in a monster with fixed choices of representatives and realizations, always chosen from the history so far. It has only finitely many branches. For each $P$ the number of possible $p$ is bounded by a constant. With $N$ an upper bound for the final number of active nodes, we may take
$$
N\le C_0\big((m+1)n\big)^{C_0} \tag{3}
$$
for a constant $C_0$ depending only on $M$ and the fixed coordinatization. Indeed each level increases a previous bound $N_0$ by at most a constant times $(1+N_0)^b(m+1)n$, and there are a bounded number of levels.

## 6. The simultaneous extension event

Put $\eta=\delta/2$. We want the following to hold for all active downsets $T$ of size $t\le m$, all requests $(P,p)$ with $P\subseteq T$, and all their blocks $J$ with no marked node in $T$:

> **(3a)** For every strong type $q$ over $B_T$ extending $p$ and nonforking over $P$, at least $n\eta^t$ of the $u$ in $J$ have $x_u$ of strong type $q$ over $B_T$.

Here a strong type over a real tuple means a type over its algebraic closure. As $P\subseteq\overline{B_T}$ this extension condition is well defined. For $T$ empty the assertion is automatic. The order of the experiment is important, since a context $T$ may contain nodes created **after** the block whose witnesses we test.

We use the elementary bound that for $l$ successive trials with conditional success probabilities at least $\rho$ given all previous outcomes, the probability of fewer than $l\rho/2$ successes is at most $\exp(-l\rho/8)$. For instance, apply Markov's inequality to the exponential of minus the number of successes, using the conditional moment bound $1-\rho(1-e^{-1})$ at each trial.

**Case 1: the context precedes the block.** Fix the history before a block and one such $T$ and $q$, with $t\ge1$. At each creation the restriction to $D(B_T)$ has probability at least $\delta^t$ of giving $q$, by §4 and (1), since $|D(B_T)|\le bt$. The trial bound applies even though the ambient downset grows. Since $\eta^t\le\delta^t/2$, failure has probability at most $\exp(-n\eta^m/8)$.

**Case 2: the last node $v$ of the context is later than the block.** Fix the history just before creating $v$. We consider all earlier blocks $J$, with request $(P,p)$, and earlier downsets $T_0$ of size $t-1<m$ disjoint from $J$ with
$$
P\subseteq T_0,\qquad P(v)\subseteq T_0.
$$
The latter predecessor set is known at this time. These are exactly the conditions needed here for $T=T_0\cup\{v\}$; if $P\subseteq T$ for an earlier block, its already active predecessors lie in $T_0$. Write $B=B_{T_0}$ and $a=x_v$.

Condition further **only** on the strong type $r$ of $a$ over $B$, not on its relations to the candidates in $J$. Since $\bar B=\overline{D(B)}$, this is just the restriction to $D(B)$ of the labels in §4. In particular $a\perp_{P(v)} B$.

We can index every desired strong type $q$ over $Ba$ by its restriction $q_0$ over $\bar B$ and the atomic diagram of the pair of real tuples $(x,a)$, where $x\models q$. Indeed $x\perp_P Ba$ implies $x\perp_B a$ as $P\subseteq\bar B$; by binary quantifier elimination the two pieces give the ordinary type over $Ba$, and Lemma 1 with base $B$ upgrades it to the strong type. Whether a pair of pieces is possible depends only on $r$ given the history, since realizations of $r$ are conjugate over $\bar B$. Thus the indexing can be done before exposing any further labels. In particular no choice of orientation of extra algebraic points over $Ba$ is being conditioned on.

Assume the earlier test for $q_0$ on $T_0$ succeeded. Fix all its matching candidates $u\in J$, at least $n\eta^{t-1}$ of them. For these put
$$
E_0=D(B),\qquad E_u=E_0\cup D(x_u).
$$
The increments $E_u\setminus E_0$ are pairwise disjoint by (2): candidates have the same predecessor set $P\subseteq E_0$. Each increment has size at most $b$.

For any one feasible pair of pieces and any such $u$, there is an allowed extension of $r$ to $E_u$ making the required atomic diagram with $x_u$. To see this, take some $a^*\models r$ and a witness $x^*$ of the feasible prescription, with $x^*\perp_P B a^*$. Then $a^*\perp_B x^*$, so $a^*\perp_{P(v)} B x^*$ by transitivity. An automorphism over $\bar B$ can move $x^*$ to $x_u$, as their strong types over $B$ coincide. The image of $a^*$ gives the required strong type over $B x_u$, or equivalently over $E_u$. It is nonforking over $P(v)$ and extends $r$.

By §4, conditional on $r$ the required diagrams for the different $u$ are independent events, each of probability at least $\delta$. Indeed each diagram is read from the sampled restriction to $E_u$, as $x_u\in\overline{E_u}$ coordinatewise. A successful diagram realizes the required $q$ for the actual $a$: the old candidate is independent over $P$ of $B$, and $a\perp_{P(v)} B x_u$ gives $x_u\perp_B a$. Thus $x_u\perp_P Ba$, and the uniqueness by Lemma 1 applies. The probability of fewer than $n\eta^t$ survivors is at most $\exp(-n\eta^m/8)$.

**Simultaneity.** The number of tests can be bounded before any union bound. For fixed $(P,p)$ and context $T$, a nonforking strong type over $B_T$ extending $p$ is specified by the ordinary type over $B_T$ and $p$, by Lemma 1. The number of ordinary types for a bounded real tuple over $O(t)$ real entries is at most $C_1^{t+1}$ by binary quantifier elimination. The same bound, after increasing $C_1$, covers the feasible pairs of pieces in Case 2 at any fixed value of $r$. At each block start and each node creation there are at most $(N+1)^{O(m+1)}$ choices of block and context from the past. Thus the probability that Case 1 fails somewhere, or a Case 2 test fails despite its earlier test succeeding, is bounded by
$$
(N+1)^{O(m+1)} C_1^{O(m+1)}
\exp(-n\eta^m/8).
$$
This uses conditional union bounds at the time of each test and then sums over at most $2N$ times (absorbed in the displayed factor), not a union over all histories. Each required test is covered: a disjoint block is consecutive, so the last context node is before or after the entire block. Induction on context size in Case 2 yields (3a).

With $n=\lceil(2/\eta)^m\rceil$, the logarithm of the prefactor is $O(m^2)$ by (3), whereas $n\eta^m\ge 2^m$. Thus (3a) holds with positive probability for all large $k$, and for each smaller $k$ by increasing $n$ if necessary. Fix an outcome satisfying it.

## 7. Realizing the ambient types

Let $S$ be the final active downset, and let $F$ be the finite induced set of **all real elements** in $\bar S$. The auxiliary witnesses need not belong to $F$. By (1) a real element belongs to $F$ exactly when its nodes are in $S$. Its node set has at most $b$ elements, and each set of at most $b$ nodes has a uniformly bounded number of algebraic real elements over it. Hence
$$
|F|\le C_2(1+N)^b\le C_M^k
$$
after adjusting constants.

Let $B\subseteq F$ have size at most $k$, and let $z$ be a real element of the monster. Start with $T=D(B)\subseteq S$. We move $z$ by automorphisms fixing $B$ so that its nodes eventually all belong to $T$, enlarging $T$ one node at a time. If there is a node of $D(z)$ outside $T$, choose a minimal such node $u$, with representative $e$. Then $P=P(u)\subseteq T$ and $e\perp_P T$ by (1). Here and throughout, $|T|\le b(k+1)=m$.

By extension we may first move $e$ together with $z$ over $\bar T$ so that $e\perp_T B_T$ and hence $e\perp_P B_T$. This fixes $B$ pointwise. Choose a tagged real witness $x$ coding this representative, independent of $B_T$ over $e$; thus $x\perp_P B_T$, since $P\subseteq\bar e$. Its strong type over $P$ is a request type $p$. Among the $m+1$ blocks for this request at least one misses $T$. By (3a) it contains $w$ with
$$
x_w\equiv_{\overline{B_T}} x.
$$
An automorphism over $\overline{B_T}$ taking $x$ to $x_w$ sends the designated node to $w$ and fixes $\bar T$ pointwise. Apply it to $z$. Now enlarge $T$ by $w$. This is a downset, and the number of missing nodes of the current $z$ has decreased. Existing nodes in $T$ could not have been lost. After at most $b$ steps the image of $z$ lies in $F$ and realizes its original type over $B$.

Finally, this finite diagram embeds in $M$ by elementarity. Its image has the asserted extension property since types on real tuples are determined by diagrams. For clarity, this property implies agreement with $M$ on sentences of quantifier rank at most $k$: maintain a partial isomorphism on the elements so far chosen in a $k$-round back-and-forth game. To answer a move in $M$, transport the desired type to the old tuple in $F$ by homogeneity of $M$, then use the extension property of $F$. For a move in $F$ use homogeneity of $M$ in the other direction. This proves the finite submodel property. $\square$

## References

* [K] V. Koponen, [Binary simple homogeneous structures](https://arxiv.org/pdf/1609.02433), arXiv:1609.02433, Introduction p. 3 and §§2–3, especially Facts 2.1, 2.4, 3.5, Assumption 3.3 and Lemma 3.7. For the independence theorem see also F. O. Wagner, *Simple Theories*, Theorem 2.5.20.
* [I] V. Koponen, [Independence and the finite submodel property](https://www.sciencedirect.com/science/article/pii/S0168007208001553), *Annals of Pure and Applied Logic* 158 (2009), 58–79; [earlier report](https://citeseerx.ist.psu.edu/document?doi=2125e28803562ed420dd7f1169c750172ee822bd&repid=rep1&type=pdf). For earlier work on finite satisfiability and coordinates see also M. Djordjević, [Finite satisfiability and $\aleph_0$-categorical structures with trivial dependence](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/abs/finite-satisfiability-and-0categorical-structures-with-trivial-dependence/0D3D7AA5EB5DF7C6331589C2135FFD82).
