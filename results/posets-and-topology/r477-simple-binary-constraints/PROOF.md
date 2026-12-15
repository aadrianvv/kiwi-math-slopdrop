# Finite constraints and decidability for all binary simple homogeneous structures

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r477.md). This is not peer review or formal verification.

Research manuscript, 14 December 2026. The stated scope has had a full internal proof review, not external refereeing. See [source and scope notes](../../../review/reports/r477.md#5-prior-work).

## 1. The result

Let $M$ be a countably infinite homogeneous structure in a **finite relational** language of arity at most two. Homogeneity means that every isomorphism of finite induced substructures extends to an automorphism. Assume that $\operatorname{Th}(M)$ is simple in the model-theoretic sense. A **constraint** is a finite structure not embedding into $M$ as an induced substructure, every proper induced substructure of which does embed.

**Theorem.** There are only finitely many constraints up to isomorphism. More precisely, put
$$
d=\max_x\operatorname{SU}(x),\qquad
c=\max_{|A|\le d} \#\{\operatorname{tp}(x/\operatorname{acl}^{\rm eq}(A)):x\in M\},
$$
where $x$ is a single real element and $A$ a finite set of real elements. Every constraint has at most
$$
1+d+(d+1)c
$$
vertices. In particular there are only countably many such $M$ up to isomorphism in each fixed language. For every such $M$, its first-order theory is decidable, in fact in polynomial space.

This answers the decidability question in [K, Introduction, printed p. 3]. We do not address the separate finite submodel property there. The finite-constraint assertion is the general finite-constraint target of [R, Introduction, printed p. 3]. Rönchen [R, Theorems 10.2 and 10.4] proves the stronger bound three under an additional algebraic closure property. We do not assume that property or claim the bound three. There need not be a numerical bound depending only on the language: the homogeneous equivalence relation with infinitely many classes each of size $m$ is stable, and the single class of size $m+1$ is a constraint. Nothing here gives a corresponding ternary statement.

## 2. A strong-type lemma

We recall the inputs. The theory is $\omega$-categorical and eliminates quantifiers. We work in a sufficiently saturated homogeneous elementary extension, writing $\bar A=\operatorname{acl}^{\rm eq}(A)$, $u\equiv_A v$ for equality of complete types, and $u\mathrel{\perp}_A v$ for nonforking independence. Here and below a type over $\bar A$ is called a strong type over $A$. For finite $A$, only finitely many such types are realized in any fixed tuple of sorts [K, Fact 2.1]; the count for real singletons is the same in $M$ and the extension, by isolation and elementarity on imaginary sorts. The theory is supersimple of finite SU-rank and has trivial dependence [K, Fact 2.4]. These facts and oligomorphicity make $d,c$ finite. We use the usual nonforking calculus, including extension, symmetry, transitivity, base monotonicity and invariance under passage to algebraic closure. With finite SU-ranks a forking extension strictly lowers the nonnegative integer rank.

We use the independence theorem for $\omega$-categorical simple theories over a finite base $A$ [K, §2.3]: given $B\mathrel{\perp}_A C$, nonforking types over $\bar A B$ and $\bar A C$ agreeing on $\bar A$ have a common realization independent of $BC$ over $A$. Iterating gives the same assertion for finitely many mutually independent parameter tuples, with one type over each tuple together with $\bar A$. Indeed the realization for the first tuples is independent of their union over $A$, and the next tuple is independent of that union. The use of the theorem always includes independence of the parameter sides.

**Lemma.** Let $A\subseteq B$ be finite real sets, and $x,y$ single real elements with
$$
x\equiv_B y,\qquad x\equiv_{\bar A} y,\qquad x\mathrel{\perp}_A B.
$$
Then $x\equiv_{\bar B}y$.

**Proof.** It suffices to handle $x\mathrel{\perp}_A y$. Indeed one can take $z\equiv_{\bar B}x$ independent of $xy$ over $\bar B$. Then $z\mathrel{\perp}_A Bxy$ by transitivity, and we can apply the independent case to $(x,z)$ and $(z,y)$.

Assume this extra independence. If $x=y$ there is nothing to prove. Write $q=\operatorname{tp}(x,y/\bar A)$. We can realize arbitrarily large finite independent lists
$$
x_1,\dots,x_m,\qquad (x_i,x_j)\models q\quad(i<j),
$$
over $\bar A$. Start with $x_1=x$. To append an element, transport the type of $y$ over $\bar A x$ to each $x_i$ by an automorphism fixing $\bar A$. These types are nonforking over $A$ and have the same restriction to $\bar A$, since $x\equiv_{\bar A}y$. Apply the iterated independence theorem.

Now enumerate $B$ by a tuple $b$. Transport $\operatorname{tp}(b/\bar A x)$ to each $x_i$ in the same way. Again the types are nonforking over $A$ and agree on $\bar A$, so a single $b'$ simultaneously realizes them. Applying an automorphism over $\bar A$ carrying $b'$ back to $b$, we obtain a list $u_1,\dots,u_m$ with
$$
u_i\equiv_B x\quad\text{and}\quad (u_i,u_j)\equiv_{\bar A}(x,y)\quad(i<j).
$$
Choose $m$ larger than the number of strong singleton types over $B$. Some $i<j$ satisfy $u_i\equiv_{\bar B}u_j$. **Binarity is decisive here:** $(u_i,u_j)\equiv_B(x,y)$, since the two singleton types over $B$ and the pair type over the empty set determine all atomic facts, and we have quantifier elimination. An automorphism fixing $B$ carrying this pair to $(x,y)$ permutes $\bar B$ setwise and hence preserves equality of types over $\bar B$. This proves the lemma. $\square$

## 3. Omitting one vertex at a time

Suppose a constraint has universe $B\cup\{*\}$ larger than the claimed bound. Embed $B$ in $M$ and identify it with its image. For each proper $S\subsetneq B$ the prescribed diagram of $*$ over $S$ is realizable: an embedding of $S\cup\{*\}$ can be moved to agree on $S$ by homogeneity. By quantifier elimination this diagram specifies a complete singleton type $p_S$, and the types are coherent under restriction.

Choose $A\subsetneq B$ greedily, starting with the empty set and adjoining a point $i$ whenever $A\cup\{i\}\subsetneq B$ and $p_{A\cup\{i\}}$ forks over $A$. Each step lowers rank, so $|A|\le d$. At termination each $p_S$ with $A\subseteq S\subsetneq B$ is nonforking over $A$: a realization forking with $S$ over $A$ would fork with one point of $S$ by trivial dependence [K, Definition 2.3 and Fact 2.4].

For every $i\in B\setminus A$ choose $x_i\models p_{B\setminus\{i\}}$. There are more than $(d+1)c$ such indices, so a set $I$ of at least $d+2$ of them has all $x_i$ of the same strong type over $A$. For any fixed $i\in I$, the same greedy procedure for the actual type of $i$ over $B\setminus\{i\}$ gives $A_i\subseteq B\setminus\{i\}$ of size at most $d$ with
$$
i\mathrel{\perp}_{A_i} B\setminus\{i\}.
$$
Pick $j\in I\setminus(A_i\cup\{i\})$. Put $K=B\setminus\{i,j\}$; it contains both $A_i$ and $A$. Then $i\mathrel{\perp}_K j$, by base monotonicity. Also
$$
x_i\equiv_K x_j,\qquad x_i\equiv_{\bar A}x_j,\qquad
x_i\mathrel{\perp}_A Kj,\qquad x_j\mathrel{\perp}_A Ki.
$$
Our lemma upgrades the first equality to $x_i\equiv_{\bar K}x_j$. The last two independences imply $x_i\mathrel{\perp}_K j$ and $x_j\mathrel{\perp}_K i$. Apply the independence theorem over $K$ to realize simultaneously the types of $x_i$ over $\bar K j$ and $x_j$ over $\bar K i$. The resulting element is different from every point of $B$ and has every prescribed unary and binary relation, in both directions, including diagonal facts. Thus the whole diagram embeds, a contradiction.

The size bound implies finiteness of the list of constraints. That list determines the age by taking minimal failures, and the age determines the countable homogeneous structure up to isomorphism by back-and-forth. There are countably many finite lists in a fixed finite language. $\square$

## 4. Decidability

We spell out the standard deduction from finite boundedness and homogeneity, as in [Ry, Proposition 7(2)]. Fix $M$ and hardwire its finite list of constraints. The list tests whether any finite labelled diagram is realizable: quotient by the specified equalities, check that every relation is well defined, and check that no constraint embeds in the resulting finite structure. If there are nullary symbols we use their fixed values throughout.

Evaluate a formula on its admissible diagrams of free variables by induction up its syntax tree. Atomic values are in the diagram, and Boolean connectives use the restrictions of that diagram to the respective free variables. For $\exists z\,\varphi$ enumerate every admissible complete diagram extending the current one by $z$, allowing $z$ to repeat an old element or be distinct from all old ones. Accept if one extension makes $\varphi$ true. Every such extension is realizable over **the given old tuple**: move the old entries of any realization onto that tuple by homogeneity. Conversely any witness determines one of the extensions. Universal quantification is dual. The empty diagram thus decides each sentence. Evaluating these rules by depth-first recursion and enumerating extensions one by one uses polynomial space: in a fixed binary language a diagram and its enumeration counter use at most quadratic space in the number of variables, and the stack depth is linear in formula length.

This is a decision procedure for each fixed $M$, or uniformly given its correct finite constraint list. No algorithm to extract that list from the language or an arbitrary presentation, or to recognize amalgamation classes, is asserted.

## References

* [K] V. Koponen, [Binary simple homogeneous structures](https://arxiv.org/pdf/1609.02433), arXiv:1609.02433, in particular Facts 2.1 and 2.4 and §2.3. The independence theorem is used in its usual nonforking amalgamation form (cf. F. O. Wagner, *Simple Theories*, Theorem 2.5.20).
* [R] P. Rönchen, [Constraints of Binary Simple Homogeneous Structures](https://www.diva-portal.org/smash/get/diva2%3A1250122/FULLTEXT01.pdf#page=5), Uppsala University, U.U.D.M. Project Report 2018:39, Introduction and Theorems 10.2, 10.4.
* [Ry] J. Rydval, [Using Model Theory to Find Decidable and Tractable Description Logics with Concrete Domains](https://tud.qucosa.de/api/qucosa%3A79907/attachment/ATT-0/?L=1#page=40), dissertation, TU Dresden (2022), §4.4, Proposition 7.
