# Monadic NIP and exponential orbit growth without an arity bound

Research draft. Proposed proof, not externally verified. The proof uses the separate proposed [two-sided patch theorem](PATCHES.md), called P below. We do not assume any orbit-growth limit, spectrum classification or well-quasi-ordering result.

## 1. The problem

For a countably infinite $\omega$-categorical structure $M$ in a countable language let $G=\operatorname{Aut}(M)$ and let $f_M(n)$ count $G$-orbits on $n$-element sets.

**Theorem.** The following are equivalent:

1. $M$ is monadically NIP (every expansion of a model of its theory by unary predicates is NIP).
2. For some $C$ one has $f_M(n)\le C^n$ for all $n\ge 1$.

If these conditions fail then, for some $c>0$ and all sufficiently large $n$,
$$
 f_M(n)\ge \left(\frac{c n}{(\log n)^2}\right)^n .
$$

This addresses [Braunfeld, *Monadic stability and growth rates of $\omega$-categorical structures*, Conjecture 2, preprint p. 12](https://arxiv.org/pdf/1910.04380#page=12) ([journal version](https://doi.org/10.1112/plms.12429)); compare also the statement immediately following Theorem 1.4 of [Bodor, *Structures with not too fast unlabelled growth*](https://www.cambridge.org/core/journals/journal-of-symbolic-logic/article/structures-with-not-too-fast-unlabelled-growth/F96E4D6688BE25AA1DFF82321B12AA49). The strict upper inequality with a possibly larger constant is equivalent. In particular we obtain the equivalence of clauses (1) and (2) in [Braunfeld–Laskowski, *Characterizations of monadic NIP*, corrected text, Conjecture 1](https://www.math.umd.edu/~laskow/Pubs/CharNIPCorr.pdf#page=2), and the exponential-to-factorial gap of Macpherson's 1987 Conjecture 3.5 as formulated in their Remark 5.4. For homogeneous relational presentations, orbits on finite sets correspond to isomorphism types in the age (include any finitely many named constants in substructures, with the corresponding bounded size shift). We do not address the antichain clause here.

The direction (2) implies (1) is known by Braunfeld–Laskowski, Theorem 5.3, using a canonical relational presentation. The converse is the point. In bounded relational complexity, one can try to describe a diagram by a binary tree carrying small-arity colour tables, as in the earlier [finite-signature draft](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/7cd969449ea50530b93ed2b1849978f172010ac2/research/monadic-nip-homogeneous-binary/GROWTH.md). Here this would leave tables of unbounded arity. Instead we glue **whole finite configurations**. The groups actually supported on each side of a cut will act oligomorphically. Taking a finite-index residual deals with any finite quotients coupling the two sides, without a finiteness assertion about the total profinite quotient. For indiscernible sets, the key is to forget the parameter selecting one branch when recursing on all the other branches.

## 2. Inputs and notation

Assume (1) through §8. We work in the countable model $M$, using a monster elementary extension when matching infinite indiscernibles, applying compactness or moving entire sequences. Finite tuples in $M$ with equal complete types over finite parameters are matched in $M$ by automorphisms fixing those parameters. The number of types at each fixed finite arity over the empty set is finite.

We use the following results and terminology.

* [Braunfeld–Laskowski, *Indiscernibles in monadically NIP theories*, §2.1, Theorem 2.12](https://www.math.umd.edu/~laskow/Pubs/Distal.pdf#page=4): an endless indiscernible sequence indiscernible over each of a set of singleton parameters separately is indiscernible over that set (**triviality**); no singleton breaks two mutually indiscernible sequences (**exclusion**). Here a break means failure of indiscernibility on naming that singleton. A sequence is indiscernible if equal-length increasing lists have equal types. An indiscernible set requires this for all reorderings as well. For such sets triviality applies with arbitrary orderings of type $\mathbb Q$, comparing two arbitrarily ordered lists via the same disjoint third list if needed.
* P §2: for any countably infinite indiscernible set $K$ of singletons and any singleton $y$, removing at most one term from $K$ makes it an indiscernible **set** over $y$. Such a $K$ and a **carrier** (a $\mathbb Q$-indexed indiscernible sequence of distinct singletons which is not an indiscernible set) cannot share four terms.
* For a carrier $I$, let $X(I)$ be the set of singletons breaking $I$. P §§2–4: $I\subseteq X(I)$; breaks persist after finite deletions; for a fixed $h$ the following frame property holds. If $I,J$ share an ordered list of $2h$ terms and $L$ is any $\mathbb Q$-indexed subsequence of $J$ between the two halves of the list, then $X(L)\subseteq X(I)$.
* P §5: for each $p$ there is a uniform finite bound $K_p$ on the number of complete types of tuples in $X(I)^p$ over the whole exterior $M\setminus X(I)$. We need only this direction of the two-sided theorem.

The group notation $G_F$ always means the pointwise stabilizer of the finite set $F$. A subset $B$ is called **named by** $F$ if it is invariant under $G_F$, equivalently definable over $F$. There are only finitely many choices of such $B$ for a fixed $F$, since $G_F$ has finitely many orbits on elements. For $B\subseteq M$ write
$$
 N(B)=\{g\in G:g\text{ fixes every element of }M\setminus B\}.
$$
We call $B$ **supported** if this group acts oligomorphically on $B$, meaning that it has finitely many orbits on $B^p$ for each fixed $p$. The action on $B$ is closed: extend permutations by the identity on the exterior. We use also $N(B)_F=N(B)\cap G_F$, which has the same oligomorphicity property when $B$ is supported.

## 3. Supported gluing and finite residuals

For a closed permutation group $H$ on a countable set put
$$
 H^\circ=\bigcap\{U:U\trianglelefteq H,\ U\text{ open},\ [H:U]<\infty\}.
$$
Use the topology of pointwise convergence on permutations. This is a normal subgroup, preserved by topological isomorphisms. If $L\le H$ with its subspace topology, then $L^\circ\le H^\circ$ by pulling back open normal subgroups of finite index. For a supported group we may take the residual either on its support or on all of $M$, as the topologies agree.

**Residual lemma.** If $H$ is oligomorphic then so is $H^\circ$.

**Proof.** At each arity $p$ every $U$ above has finitely many orbits on $p$-tuples. Its orbit equivalence relation is $H$-invariant by normality. Only finitely many such relations are possible, since $H$ has finitely many orbits on $2p$-tuples. Their intersection is attained by one such $U_p$, by intersecting finitely many subgroups, so has finite index as an equivalence relation.

The intersection relation is exactly the orbit relation of $H^\circ$. Given a match of two $p$-tuples under it and an extra entry on one side, use $U_{p+1}$ to realize the old match and take along the extra entry. The extended match satisfies the intersection relation at arity $p+1$. Use inverses for the reverse extension. Back-and-forth gives a permutation realizing the match and locally in every $U$; each $U$ is closed since it is open in the closed group $H$. This proves the claim. $\square$

We will repeatedly use this consequence of the definition: $H^\circ$ preserves each individual class of any finite $H$-invariant partition of an invariant set of finite tuples (of a fixed length). Indeed the kernel of the action on those classes is open: fix the entries of one representative per class.

**Support lemma.** Suppose $B$ is named by a finite $A$ and the number of realized types of $B^p$ over $D=M\setminus B$ is finite for each $p$. Then both $B$ and $D$ are supported.

**Proof.** The finite type condition still holds over $D\cup A$, by appending the fixed entries of $A\cap B$. Equal types over $D\cup A$ can be matched by $N(B)_A$. To extend a finite match inside $B$ by one further element, one can do it over any finite part of $D$ together with $A$; such matches stay in $B$ since $A$ names $B$. If no extended match worked over all $D\cup A$, finitely many possible extended types allow us to rule each one out by finitely many parameters of $D$, contradicting the preceding sentence. Back-and-forth thus gives the required permutation of $B$ fixing $A\cap B$. Its extension by the identity on $D$ is in $G$ since every finite restriction preserves types. Thus $B$ is supported.

Now $N(B)_A$ is normal in $G_A$ and has finitely many orbits on $B^p$ for each $p$. So $G_A^\circ$ preserves each of those orbits. For every $g\in G_A^\circ$ the restriction $g|B$ therefore agrees locally with $N(B)_A$ and hence is induced by an element of $N(B)_A$, by closedness on $B$. Cancelling that action leaves $g|D$ induced by $N(D)_A$. Since $G_A^\circ$ is oligomorphic by the residual lemma, $D$ is supported. $\square$

**Gluing rule.** Suppose $B$ is supported and named by $A$. Given a finite parent guard $F$, put $E=(F\cap B)\cup A$. Any match on $B$ by $G_E^\circ$ of finite tuples can be made by
$$
 (N(B)_E)^\circ\ \le\ G_F^\circ .
$$
Indeed $N(B)_E$ is normal in $G_E$, and its residual has finitely many orbits on each $B^p$ by the residual lemma. These orbits form a $G_E$-invariant partition, so each is preserved by $G_E^\circ$. The inclusion follows since $N(B)_E$ fixes $F$ pointwise. This applies to sets as well, taking an enumeration and its image. We will apply the same rule on $D$ when it too is supported and sometimes use a smaller guard there.

## 4. Cuts built from carriers

Suppose $I$ is a carrier in $M$, with $2h$ listed terms as in the frame property and an open middle interval $L$ of type $\mathbb Q$ between the two halves. Put into $A$ these $2h$ terms and one central term $a\in L$. Set
$$
 B=\bigcup_{g\in G_A}gX(L).
$$
Then $B$ is named by $A$ and
$$
 L\subseteq B\subseteq X(I).
$$
Indeed the upper inclusion follows from the frame property applied to $I$ and $gI$. All patches in the displayed union contain $a$.

**Claim.** $B$ and its complement are supported.

We include the compression argument to avoid any rate assumption. First, two intersecting patches $S=X(J)$ and $T=X(K)$ have infinitely many terms of $J$ in $T$ or infinitely many terms of $K$ in $S$. Otherwise remove all such terms on both sides. The two remaining sequences are mutually indiscernible by triviality, but still broken by an element of the intersection by persistence, contrary to exclusion.

Orient the pair so that infinitely many terms of $J$ belong to $T$. Given finite $U\subset S$ and finite $D_0\subset M\setminus S$, one can move $U$ into $T$ by an automorphism fixing $D_0$. Choose a finite increasing list from $J$ containing witnesses to all the breaks by members of $U$; call its length $l$. Within the terms of $J$ belonging to $T$, colour increasing lists of length $j$ for $1\le j\le l$ by type over $M\setminus T$. Each palette is finite by P. Ramsey gives a list of length $l$ homogeneous for each length. Send the witness list to it over $D_0$ by indiscernibility of $J$ over $D_0$, using triviality. No image of an element of $U$ can lie outside $T$, since it distinguishes equal-length increasing sublists of that target list.

For any finite family of patches sharing a point, this transfer can compress finite data in their union into one patch, fixing a prescribed finite set outside the union and leaving the final patch disjoint from that set. Indeed orient any pair $S\to T$ as above, move all data in $S$ and the common point into $T$, and fix the other data and prescribed exterior points. Keep $T$, discard $S$, transport all other patches. The new common point is the image of the old one and all data are still covered. This reduces the number of patches, and we iterate.

Take any finite list of distinct types of tuples in $B^p$ over $M\setminus B$. Choose representatives and a finite exterior set distinguishing them. Use a finite subfamily of the above union covering all representatives, and compress them simultaneously, fixing the distinguishing set. The last patch need not lie inside $B$, but it misses this set. Hence the number of distinct types is at most $K_p$ by P. This proves the claim by the support lemma.

## 5. Indiscernible sets: support and overlap

Let $K$ be a countably infinite indiscernible set of singletons. For any singleton $y$, put $\sigma_K(y)=*$ if $K$ is an indiscernible set over $y$; otherwise put $\sigma_K(y)=a$ where removing $a$ repairs indiscernibility over $y$, as in P §2. This is well-defined. In fact $K\setminus\{a\}$ is an indiscernible set over $y,a$ jointly, by triviality. Thus if $y$ breaks $K$, there is an arity at which a list containing $a$ is distinguished over $y$ from a list avoiding it, with $a$ in a specified position. At that arity **any** choices of other distinct terms work. In particular every infinite subset containing $a$ still breaks over $y$ (as a set and in any ordering of type $\mathbb Q$), whereas a subset omitting $a$ does not. This also proves uniqueness. For $y\in K$ we have $\sigma_K(y)=y$.

Write $Y_a^K=\{y:\sigma_K(y)=a\}$. These cells are disjoint on $K$ in the sense that different indices have disjoint cells. They need not cover the whole model. There is no assumption that a uniform arity tests the exceptional index.

**Overlap lemma.** Suppose $K,H$ are two such sets sharing at least three terms. Then
$$
 Y_a^K=Y_a^H\quad\text{for every }a\in K\cap H.
 \tag{1}
$$
Moreover, for any finite $A\subseteq K\cap H$ with at least three terms there is an indiscernible set containing $A$ with infinitely many terms from each of $K$ and $H$.

**Proof.** First, for each fixed $x\in K$, only finitely many $y\in H$ have $\sigma_K(y)=x$. Suppose infinitely many do. Fix three common terms. Choose an infinite $K_0\subseteq K$ outside those three and $x$, on which the record of $\sigma_H(u)$ among the three (or none) is constant. Choose a common term $z$ among the three different from that record, $x$ and $\sigma_H(x)$. This is possible: if $x$ is one of the three then $\sigma_H(x)=x$.

Choose $y\in H$ with $\sigma_K(y)=x$ such that $y\ne z,\sigma_H(x)$ and infinitely many $u\in K_0$ have $\sigma_H(u)\ne y$. This excludes at most one extra choice of $y$ since at most one value can occur cofinitely on $K_0$. Choose finitely many such $u$ as pads and a replacement for $x$, sufficient to witness that $y$ distinguishes a list containing $x$ from one omitting it, as above. These lists omit $z$. Neither $y$ nor $z$ is an $H$-support of $x$ or any chosen $u$. Remove the finitely many such supports from $H$. Triviality makes the remaining set indiscernible over $x$ and the chosen $u$ jointly. Hence the same distinction holds with $z$ replacing $y$, impossible since $z$ is another member of $K$ outside the lists. This proves finiteness, symmetrically in both directions.

In fact if $x\in K\cap H$ no $y\in H\setminus\{x\}$ has $\sigma_K(y)=x$. Otherwise take $z$ common and distinct from $x,y$. By the finiteness just proved, infinitely many $u\in K$ avoid both $y,z$ as values of $\sigma_H(u)$. Now use the same replacement argument: $x$ itself has $H$-support $x$ and the lists may again be chosen to omit $z$.

We construct the indiscernible set in the second assertion. If $K\cap H$ is infinite take that intersection. Otherwise choose infinite $K_0\subseteq K\setminus H,\ H_0\subseteq H\setminus K$ so that no member of either has its support in the other, in either direction. This is possible by alternating choices and avoiding finitely many exclusions at each step, using finiteness of incoming supports and uniqueness of outgoing ones. No term chosen has support at a common term by the preceding paragraph. Thus $K_0\cup A$ is an indiscernible set over $H_0$, and $H_0\cup A$ is one over $K_0$, by triviality. Their union is an indiscernible set: transpositions within either set fixing all other terms of the union can be realized in the monster, and they generate all finite permutations of the union by using a common term. Call the resulting set $J$.

If $a$ is common take $A$ containing it. Whenever two indiscernible sets intersect in an infinite set containing $a$, their $a$-cells agree: restriction to the intersection preserves exactly support at $a$ in either set. Apply this first to $K,J$ and then to $J,H$. This proves (1). $\square$

In particular $Y_a^K$ in $M$ is named by $a$ and any two other terms of $K$, since an automorphism fixing them transports $K$ to a set with this overlap. The same facts hold when the indiscernible sets are taken in an elementary extension.

## 6. Oligomorphic support on cells

**Cell lemma.** For each $p$ there are uniformly finitely many types of tuples of $(Y_a^K)^p$ over $M\setminus Y_a^K$. Consequently $Y_a^K$ and its complement are supported.

**Proof.** First, a synchronized-column observation. Suppose $(t_i,\bar b_i)_{i\in\mathbb Q}$ is an indiscernible sequence of rows, the $t_i$ enumerate an indiscernible set $H$ and every coordinate of $\bar b_i$ has $H$-support $t_i$. If the marker column $(t_i)$ is indiscernible over $y$, then the data column $(\bar b_i)$ is indiscernible over $y$.

Indeed, suppose $y$ breaks the data column, and restrict to a bounded open interval containing finite witnesses. Transport this interval onto each of two separated bounded open intervals of the marker sequence by two order automorphisms of the whole marker sequence, extended to monster automorphisms fixing $y$ (use rational endpoints). Denote the two marker intervals by $I_1,I_2$ and corresponding transported data intervals by $L_1,L_2$. Every data coordinate in $L_i$ breaks $I_i$ since the exceptional marker is still present. Also $L_i$ is mutually indiscernible with the other marker interval by joint indiscernibility of the corresponding transported rows on separated ranges. Thus by exclusion, no data coordinate in $L_i$ can break $L_{3-i}$, and by triviality the two data sequences are mutually indiscernible. But $y$ breaks both, a contradiction.

Now suppose the type bound fails. Take arbitrarily many $p$-tuples in $Y_a^K$ distinguished over a common finite exterior subset $D_0$, with $K,a,D_0$ allowed to vary. Remove from $K$ the finitely many supports of $D_0$; the remaining $K'$ contains $a$ and is an indiscernible set over $D_0$. For each tuple move its marker $a$ to a different assigned term $t_i$ of $K'$ by permuting $K'$ over $D_0$ in the monster, carrying the tuple along to $\bar b_i$. Each data coordinate has support $t_i$ on $K'$; all data tuples still have distinct types over $D_0$.

From the arbitrarily long lists of rows $(t_i,\bar b_i)$ thus obtained, retain four actual rows of one example extending to a $\mathbb Q$-indexed indiscernible sequence of rows over the empty set. As in P §5, for every $k$ one can extract $k$ rows homogeneous for increasing-sublist types through length $k$ by finite Ramsey. A diagonal limit of these types, finite in number at each length, gives the infinite sequence by compactness. Its four-row type occurs on an actual sublist, so align by an automorphism. We do not name $D_0$ in the extraction.

The extended marker column is an indiscernible set $H$, since it shares four terms with $K'$ and so cannot be a carrier. By (1), every retained data coordinate has support its own marker on $H$. The same holds on all rows, since order automorphisms of the full indiscernible row sequence act transitively on rows. No retained marker is a support of any element of $D_0$ on $H$, again by (1). Delete the finitely many rows indexed by those supports, retaining all four matched rows. The remaining marker column is an indiscernible set over $D_0$; the support property continues to hold on the remaining sequence. The synchronized-column observation, applied to each singleton of $D_0$, and triviality make the data column indiscernible over $D_0$. This contradicts the retained distinctions. Apply the support lemma for the last assertion. $\square$

## 7. Forgetting a marker on the exterior

For a cut naming $Y_a^K$ we could use the gluing rule of §3 with $a$ among the defining parameters. But this would charge the exterior child for the very parameter we wish to discard. The following is the stronger rule.

**Fresh-marker lemma.** Let $A\subset K$ consist of three terms, $a\in K\setminus A$, $B=Y_a^K$ and $D=M\setminus B$. Let $E\subset D$ be finite and contain $A$. Any match of finite tuples from $D$ by $G_E^\circ$ can be made by $(N(D)_E)^\circ$.

**Proof.** Fix an arity $p$. For $\bar d,\bar e$ arbitrary $p$-tuples from $M$, choose any $t\in K$ **fresh**, meaning not a support on $K$ of any entry of $E,\bar d,\bar e$. Define $D_t=M\setminus Y_t^K$. Declare $\bar d\sim\bar e$ if they lie in the same orbit of
$$
 (N(D_t)_E)^\circ .
$$
They both lie in $D_t^p$ and $E\subset D_t$. The definition is independent of the fresh choice. All fresh terms have the same type over $E,\bar d,\bar e$ by triviality after removing finitely many supports. An automorphism of $M$ fixing these parameters and matching two fresh terms carries the corresponding cells onto one another, by (1) since $A$ stays fixed. Conjugation thus transports the displayed group and preserves the comparison.

This gives an equivalence relation, by using a common fresh marker for any three tuples. It has finite index: fixing a single $t$ fresh over $E$ gives finitely many orbits on $D_t^p$ by the cell and residual lemmas. The number is the same for every $t$ fresh over $E$, by the same conjugation argument. A finite family of pairwise inequivalent tuples can all be tested at one common fresh marker and hence is bounded in size by this number.

We check $G_E$-invariance, even though $K$ itself need not be invariant. If $g\in G_E$, then $H=gK$ shares $A$ with $K$. For any fixed $E,\bar d,\bar e$, use the indiscernible set $J$ of the overlap lemma, containing $A$ and with infinite intersections with both $K,H$. Compare the construction using $K$ with that using $J$: choose a common marker in $K\cap J$ fresh for both. The compared cells agree by (1), so the equivalence test is the same. Similarly the test using $J$ equals that using $H$. Thus the relation is unchanged by replacing $K$ by $gK$; by transport it is $G_E$-invariant.

The residual $G_E^\circ$ therefore preserves every equivalence class. But for $\bar d,\bar e\in D^p$, $a$ is itself a fresh marker, so the comparison gives exactly the stated conclusion. $\square$

In particular if $F$ is the old guard, we can take $E=(F\cap D)\cup A$. The matching group in the lemma is contained in $G_F^\circ$, because $N(D)_E$ fixes all of $F$, including the discarded parameters in $B$.

## 8. A bounded-guard description of finite sets

Let $m=\max\{2h+1,4\}$. There is a fixed $b$ such that every finite $W\subset M$ of size at least $b$ contains $4m+4$ terms of a single $\mathbb Q$-indexed indiscernible sequence of distinct points in $M$. Otherwise use arbitrarily large counterexamples, order each, and extract by Ramsey and a diagonal limit as in §6, retaining the specified number of actual terms. Such a sequence can be taken in $M$: take a countable elementary submodel containing the new sequence, identify it with $M$ by $\omega$-categoricity and match the retained finite list by its type. Increase $b$ if necessary to exceed $m+1$.

For a nonempty finite data set $V$ we count its orbit under $G_F^\circ$ for a guard $F$ of size at most $b+m$. The guard need not be disjoint from $V$. Stop with a leaf if $|V|< b$. Otherwise choose
$$
 W=\begin{cases}
 F,& |F|\ge b,\\
 V,& |F|< b.
 \end{cases}
$$
Use the sequence just obtained from $W$.

* **Carrier case.** Choose a subinterval $I$ of the sequence of order type $\mathbb Q$, and within $I$ frames and $L$ as in §4, with at least $m+1$ chosen terms of $W$ inside $L$ and at least $m+1$ chosen terms outside $I$ strictly to its right. This is possible by density. Use $B,A$ of §4 and $D=M\setminus B$. Both $B$ and $D$ contain at least $m+1$ terms of $W$, since terms to the right of $I$ do not break $I$. For the two children use data $V\cap B,V\cap D$ and guards
$$
 E_B=(F\cap B)\cup A,\qquad E_D=(F\cap D)\cup A.
$$
Each child match under the residual of its guard stabilizer can be realized in $G_F^\circ$ supported on that side, by §3.
* **Indiscernible set case.** Write $K$ for the set of terms. Choose $a$ and three other terms $A$, all among the chosen terms of $W$. Put $B=Y_a^K,\ D=M\setminus B$. Use the same data split and guards
$$
 E_B=(F\cap B)\cup A\cup\{a\},\qquad E_D=(F\cap D)\cup A .
$$
Here $a\in B$, all other chosen terms are in $D$, and $B$ is named by $A\cup\{a\}$. Apply §3 to $B$ and §7 to $D$ to realize each child match in $G_F^\circ$ supported on the corresponding side.

Omit empty children. When $W=V$ the split has two nonempty children and each guard increases by at most $m$. When $W=F$ every retained child guard is strictly smaller than $F$. This follows in the first case by dropping at least $m+1$ old parameters and adding at most $m$. In the second case $E_D$ loses at least $a$ and gains nothing since $A\subseteq F\cap D$; $E_B$ omits all chosen terms of $F$ except for the four named ones. Thus the guard bound is maintained and a unary node is possible only when the guard strictly decreases. There are at most $|V|$ leaves, at most $|V|-1$ binary nodes, and a bounded number of consecutive unary nodes anywhere. This is a finite plane tree of $O(|V|)$ nodes.

We detail why only a bounded amount of information is needed per node. For each possible $F$ the leaf orbits are bounded in number by oligomorphicity of $G_F^\circ$. At internal nodes the entire splitting instruction consists of the case, the defining list of at most $m$ parameters, the cut itself, and the activity flags for the two sides. The set $B$ is named by the defining list; thus for each fixed list there are only finitely many choices for $B$ by oligomorphicity, uniformly over lists by the finite number of list orbits under $G$. Hence there are only finitely many $G_F^\circ$-orbits of instructions. The number of possibilities at both leaves and internal nodes is uniformly bounded over all guards of the allowed sizes, since there are only finitely many $G$-orbits of such guards and conjugation respects the residuals.

For each guard fix representatives of these possibilities, indexed from a common finite palette. Given a split, normalize it to its representative by $G_F^\circ$, taking along both data subsets, and recurse on the transported subsets with the child guards determined by that representative. For the indiscernible set case the representative retains the required property of coming from some $K$; there is no need to record $K$ itself. By induction each labelled tree at a specified guard determines at most one orbit under the corresponding residual. Indeed after normalizing the split the child matches can be realized independently on the two sides by the rules above; composing them gives a parent match. This preserves all relations at once, regardless of arity.

There are at most exponentially many such trees: a preorder traversal with node labels and child flags is a word of length $O(|V|)$ over a fixed finite alphabet. Starting at $F=\varnothing$ proves the desired upper bound even for $G^\circ$-orbits, hence for $G$-orbits.

## 9. The large side of the gap

For completeness, failure of monadic NIP gives tuple coding as in [Braunfeld–Laskowski, Theorem 2.12, proof of (3) implies (1)](https://www.math.umd.edu/~laskow/Pubs/Distal.pdf#page=6): fixed-length tuples $a_i,b_j$ and **singletons** $c_{kl}$ with a formula $\phi$ (possibly using fixed finite parameters) such that
$$
 \phi(a_i,b_j,c_{kl})\quad\Longleftrightarrow\quad(i,j)=(k,l).
$$
All finite tables are realized in $M$. For an $s$-by-$s$ table with $s=\lfloor n/\log n\rfloor$, list all distinct entries of the row and column tuples and parameters in a prescribed order, say $\ell=O(s+1)$ points. The $s^2$ cells are distinct. Discard cells among the listed points and add any $n-\ell$ of the remaining cells to the list as an unordered set. Distinct choices are distinguished over the list by the formula. Each orbit of underlying $n$-sets permits at most $n^\ell$ markings by an ordered list. Hence
$$
 f_M(n)\ge n^{-\ell}\binom{s^2-\ell}{n-\ell}
 \ge n^{-\ell}\left(\frac{s^2-\ell}{n-\ell}\right)^{n-\ell}
 \ge \left(\frac{c n}{(\log n)^2}\right)^n
$$
for some $c>0$ and all large $n$, since $\ell\log n=O(n)$. This proves the stated gap. $\square$
