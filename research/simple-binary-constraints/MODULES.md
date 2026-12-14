# Forking slices and finite-length permutation modules

Research draft. Proposed proof, pending independent review.

## 1. The criterion and its consequences

Let $M$ be a countable $\omega$-categorical structure, $G=\operatorname{Aut}(M)$ and $H\le G$ an oligomorphic extremely amenable subgroup. All group topologies are those of pointwise convergence. Assume the theory of $M$ is simple of finite SU-rank, with **trivial forking**: if a real tuple is independent over a finite real set from each of a finite list of real tuples, then it is independent over that set from the entire list. We write $\perp$ for nonforking. The subgroup need not be the full automorphism group; the independence assumption is on $M$, not on an expansion corresponding to $H$.

For $A$ a finite set of real parameters, write $G_A,H_A$ for pointwise stabilizers. Let $X$ be a $G_A$-invariant subset of a finite tagged union of finite real tuple powers of $M$. Allow repetitions and empty tuples, and ignore tags in computing ranks and independence. For a field $F$ use the ordinary permutation module $F[X]$ of **finite** formal linear combinations. Put
$$
d=\max_{x\in X}\operatorname{SU}(x/A)
$$
with value zero if $X$ is empty. For each tuple $a\in M^{\le d}$, including the empty tuple, define the orbit-sum map
$$
p_a:F[X]\longrightarrow F[H_{Aa}\backslash X],
\qquad [x]\longmapsto[H_{Aa}\cdot x].
$$

**Theorem.** Every $G_A$-invariant subspace $U\subseteq F[X]$ satisfies
$$
U=\{v\in F[X]: p_a(v)\in p_a(U)\ \text{for all }a\in M^{\le d}\}. \tag{1}
$$
In particular the submodule poset is determined by a finite family of finite-dimensional subspaces with componentwise inclusion, by keeping $p_a(U)$ for one representative of each $H_A$-orbit of tuples $a$. The composition length of $F[X]$ as a $G_A$-module is at most
$$
\sum_{a\in H_A\backslash M^{\le d}} |H_{Aa}\backslash X|, \tag{2}
$$
independently of the field.

Here and below orbit representatives in displayed indices are understood. In (1) the parameter length, not the cardinality of the family of actual tests, is bounded. The data at all tuples in each orbit are determined by equivariance. For a finitely supported input vector only finitely many parameter orbits over its occurring atoms need to be tested, by oligomorphicity. We do not assert that every family of subspaces occurs or that generators of bounded support follow from the length estimate alone.

**Corollary.** For every countably infinite homogeneous structure in a finite relational language with simple theory and an ordered homogeneous Ramsey expansion in a finite relational language, all tuple permutation modules have finite composition length over every field, uniformly in the field for any fixed tuple length. This includes **every binary simple homogeneous structure** in a finite relational language, using the expansion theorem of [R]. The conclusion holds also after naming any finitely many elements and passes to reducts on the same domain.

Indeed the general simple homogeneous case has finite SU-rank and trivial forking by [BFM, Theorem 6.2, Definition 4.12 and Fact 6.10]. The binary case already has these properties by [K, Fact 2.4]. The automorphism group of the expansion is oligomorphic by finite relational homogeneity and extremely amenable by [KPT, Theorem 4.8]. A larger permutation group has only fewer submodules in the same tuple module. This corollary addresses these cases of Evans [E, Questions 1.1–1.2], not all finitely homogeneous structures. The general criterion does not rely on [R]; the unconditional binary application does. In the direction of local tests, [E, §2.2, Proposition 2.5 and Theorem 2.8] proves separation by orbit sums with parameters supporting the tested vector, hence of potentially unbounded length. The additional point here is the uniform rank bound on the length of the testing parameters, obtained using forking slices. For a different hypothesis, [YBK, Theorems 7.3 and 8.14] proves finite length and a local coefficient test for generically ordered binary irreflexive free-amalgamation structures, and [P] treats generically ordered free amalgamation of arbitrary arity. The present theorem neither assumes free amalgamation nor gives an exact length formula.

There is also a coefficient-ring version: for every commutative unital ring $R$, (1) holds for $R[X]$ and $G_A$-invariant $R$-submodules. In particular $R[X]$ has the ascending chain condition on such submodules if $R$ is Noetherian. This is not a finite-length assertion for arbitrary Noetherian rings.

## 2. Exactness for smooth representations

An action on a discrete vector space is smooth if every vector has open stabilizer. For a group $L$, write
$$
V_L=V/\langle gv-v:g\in L,\ v\in V\rangle_F
$$
for its coinvariants. For a permutation module this is the orbit-sum map, since any difference of basis elements in an orbit is an orbit difference, and the sums separate the remaining basis classes.

The next argument is the compact dual fixed-point method of Evans [E, §2.2, in particular Proposition 2.5], stated in the form we need.

**Lemma 1.** For any extremely amenable topological group $L$, coinvariants are exact on smooth $F$-modules over any field, and likewise with a commutative unital ring in place of $F$.

**Proof.** Right exactness is immediate from the quotient. For a smooth submodule $W\subset V$ and $w$ nonzero in $W_L$, take an additive character $W_L\to\mathbb R/\mathbb Z$ nonzero on its class. One exists by choosing a nontrivial character of the cyclic subgroup generated by that class and extending by divisibility of the circle group. Explicitly, one extends a homomorphism across a new generator by assigning any value if no positive multiple lies in the old domain, and otherwise choosing a root of the prescribed value for the least such multiple. Maximal extension then gives the assertion.

The resulting invariant additive character on $W$ has additive extensions to $V$ by the same argument. They form a nonempty compact subspace of $(\mathbb R/\mathbb Z)^V$, cut out by closed additive and restriction identities. The action by inverse translation is continuous: at each coordinate $v$ the vector $g^{-1}v$ is locally constant in $g$ by smoothness. Extreme amenability gives an invariant extension. It kills all $gv-v$ and also every scalar multiple, since $\alpha(gv-v)=g(\alpha v)-\alpha v$. It therefore kills the entire subspace divided out in $V_L$ but not $w$. This proves injectivity. $\square$

In particular a nonzero vector fixed by $L$ remains nonzero in coinvariants, by applying the lemma to its cyclic span, on which coinvariants change nothing. We use this for $L=H_A$, extremely amenable by the open subgroup result [E, Theorem 1.8]. There is no assertion of semisimplicity.

## 3. Slicing at one point

For a real element $b$ put
$$
X_b=\{x\in X:x\not\perp_A b\},
\qquad \pi_b:F[X]\longrightarrow F[X_b]
$$
where the map deletes the other basis terms. It is $G_{Ab}$-equivariant. Each retained tuple has SU-rank over $Ab$ at most $d-1$, by the defining rank drop for a forking extension.

**Lemma 2.** Suppose $v\in F[X]$ satisfies $\pi_b(v)\in\pi_b(U)$ for every real $b$. Then $w=v+U$ has finite $G_A$-orbit in $F[X]/U$.

**Proof.** Write $z$ for the concatenated real tuples in the support of $v$, in any fixed order. The class $w$ is coded over $A$ by an imaginary $e$ definable from $Az$. Indeed on the orbit of $z$ under $G_A$, each translate of $z$ specifies the same translate of $v$ unambiguously, and equality modulo $U$ defines a $G_A$-invariant equivalence relation on that orbit. Both orbit and relation are definable over $A$ by $\omega$-categoricity. Take the class of $z$, with $A$ named. This coding is equivariant and injective on the orbit of $w$. For any other representative vector of $w$ the elements fixing its occurring tuples pointwise over $A$ fix $e$ as well; equivalently $e$ belongs to the definable closure of $A$ and those tuples, by $\omega$-categoricity (or definability of the graph of the analogous orbit map).

If the orbit is infinite then $e\notin\operatorname{acl}^{\rm eq}(A)$. Choose $z'\equiv_{Ae}z$ independent of $z$ over $Ae$. The nonforking extension is available in the theory with imaginaries and may be realized in $M$ since only finitely many real parameters are needed, using $e\in\operatorname{dcl}^{\rm eq}(Az)$ and $\omega$-categoricity. We cannot have $z\perp_A z'$: their definable closures over $A$ share the nonalgebraic $e$. By trivial forking some individual real entry $b$ of $z'$ forks with $z$ over $A$. It must fork with $e$ over $A$, since $b\perp_{Ae}z$ and otherwise transitivity would give $b\perp_A z$.

Choose $u\in U$ with $\pi_b(u)=\pi_b(v)$. Every basis tuple occurring in $v-u$ is independent of $b$ over $A$, so by symmetry and trivial forking their concatenation is independent of $b$ over $A$. But $v-u$ still represents $w$, so $e$ is definable from this concatenation over $A$. This contradicts the choice of $b$. $\square$

The argument only uses trivial forking on the real sort. The step through the imaginary is important: finding a coordinate forking with one chosen representative need not by itself obstruct a different representative of the same class.

## 4. Proof of the theorem

Use induction on $d$, simultaneously for all finite $A$ and all the indicated $X$. Suppose the tests in (1) hold for $v$. For each $b$, apply induction to $X_b$ and the submodule $\pi_b(U)$: given a tuple $c$ of length at most $d-1$, the orbit-sum test for $H_{Abc}$ on $X_b$ is obtained by applying $p_{(b,c)}$ and keeping just the orbits contained in $X_b$. Consequently all these tests hold for $\pi_b(v)$, and $\pi_b(v)\in\pi_b(U)$. When $d=0$ all $X_b$ are empty and no induction is needed.

By Lemma 2, $v+U$ has finite orbit under $G_A$. It is fixed by $H_A$: the finite $H_A$-orbit in this smooth quotient is compact and discrete, and extreme amenability forces a fixed point in it. The empty-parameter test gives $p_\varnothing(v)\in p_\varnothing(U)$, so this fixed vector has zero image in the coinvariants of $F[X]/U$ under $H_A$. Lemma 1 forces $v+U=0$. This proves (1), the forward implication being automatic.

The representatives in (2) suffice to compare two submodules by (1) and equivariance. Their number and the dimensions of the target spaces are finite by oligomorphicity. Every strict inclusion increases the sum of the image dimensions by at least one, proving (2). $\square$

The proof of (1) used only orbit sums, subtraction in the quotient and exactness of coinvariants; the imaginary in Lemma 2 was defined by an invariant relation, not by naming any scalars in $M$. Thus it works verbatim over $R$. For Noetherian $R$ the finitely many targets at orbit representatives are Noetherian $R$-modules, so every ascending chain stabilizes on all those images and hence by (1) on the original modules.

In particular over a finite field there are only finitely many invariant subspaces. Also any smooth $G_A$-module generated by finitely many orbits is a quotient of a finite sum of tuple permutation modules: choose a finite tuple supporting each orbit representative and send the translates of that tuple to the corresponding translates of the representative. Hence such modules have finite length as well. This includes modules on imaginary sorts presented by definable equivalence relations on finite tuple domains.

## References

* [BFM] J. Baldwin, J. Freitag and S. Mutchnik, [Simple Homogeneous Structures and Indiscernible Sequence Invariants](https://arxiv.org/pdf/2405.08211v3#page=41), Theorem 6.2, Definition 4.12 and Fact 6.10.
* [E] D. M. Evans, [Permutation modules for Ramsey structures](https://arxiv.org/pdf/2603.29606v2), Questions 1.1–1.2, Theorem 1.8, Proposition 2.5 and Theorem 2.8.
* [K] V. Koponen, [Binary simple homogeneous structures](https://arxiv.org/pdf/1609.02433), Fact 2.4.
* [KPT] A. S. Kechris, V. Pestov and S. Todorcevic, [Fraïssé limits, Ramsey theory, and topological dynamics of automorphism groups](https://arxiv.org/pdf/math/0305241), Theorem 4.8.
* [YBK] J. Yang, M. Bojańczyk and B. Klin, [The Finite Length Property of the Rado Graph and Friends](https://drops.dagstuhl.de/storage/00lipics/lipics-vol380-lics2026/html/LIPIcs.LICS.2026.82/LIPIcs.LICS.2026.82.html), LICS 2026, Article 82.
* [P] A. Pongrácz, [Finite-length permutation modules for free-amalgamation structures of arbitrary arity](https://hexagonmath.org/2611.00356v1), November 2026 preprint.
* [R] [Finitely bounded Ramsey expansions in the binary simple case](RAMSEY.md), companion research draft.
