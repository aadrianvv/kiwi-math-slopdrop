# Every well-quasi-order is a countable union of better-quasi-orders

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r190.md)
>
> Internal AI review of a proposed proof. No external peer review or Lean verification is claimed.

## 1. Statement

The Abraham–Bonnet–Kubiś conjecture asks whether every well-quasi-order can be covered by countably many sets each of which is better-quasi-ordered in the **inherited** order. See [Abraham, question (1)](https://publications.mfo.de/bitstream/handle/mfo/2929/OWR_2005_55.pdf?isAllowed=y&sequence=1#page=48), [Abraham–Bonnet–Kubiś, p. 5](https://arxiv.org/pdf/math/0702585#page=5) and [ABDP, Conjecture 1.4](https://arxiv.org/pdf/2303.11451#page=2). We prove a stronger statement.

**Theorem.** Every well-quasi-ordered poset $`P`$, of any cardinality, admits a partition into at most countably many sets $`C`$ on each of which there is a positive finite number $`d=d(C)`$ of ordinal coordinates

```math
 h_1,\dots,h_d:C\longrightarrow\mathrm{Ord}
```

such that for $`x,y\in C`$,

```math
 \bigl(\forall j\le d,\ h_j(x)\le h_j(y)\bigr)
 \quad\Longrightarrow\quad x\le_P y. \qquad\text{(1)}
```

Here coordinates are indexed from 1 and countability includes the finite case. In particular every well-quasi-order is a countable union of better-quasi-orders.

The coordinates in (1) jointly reflect order; they need **not** preserve it. Equivalently for posets, each piece strengthens the intersection of finitely many well-orders: the tuple map is injective by antisymmetry, and one can order the tuples lexicographically with each coordinate in turn as the first coordinate. Their intersection is exactly coordinatewise comparison. Conversely, take each element’s rank in each of the well-orders. Thus the theorem also answers [Pouzet’s question immediately after Conjecture 40](https://arxiv.org/pdf/1712.09442#page=21) about finite-dimensional weakenings of wqo pieces. It does not require the inherited order itself to be finite-dimensional. The argument here only treats the well-founded case of the more general question about posets with no infinite antichain [P, slide 21].

The proof is in ZFC. We use “wqo” to mean that every infinite sequence admits $`i<j`$ with $`x_i\le x_j`$.

### Prior work and what is new

Pouzet and Sauer [PS, Problem 1.8, reference 4] credit the decomposition question to Bonnet in a December 2004 private communication. It appears as question (1) in Abraham’s contribution to Oberwolfach Report 55/2005 [A] and as the first of two conjectures in [ABK]. The second asks about generators of poset algebras, a different problem.

Countable orders admit a partition into singletons. Pouzet and Sauer [PS, Theorem 1.6] prove that a wqo interval order is itself bqo. Assous and Pouzet [AP, §5] discuss a range in which a countable union of chains suffices. Abraham, Bonnet, Džamonja and Pouzet [ABDP] obtain closure results for $`\sigma`$-bqos, including lexicographic sums and Dress–Schiffels products. Here there is no hypothesis on the size, rank or construction of the wqo. The key step is to lift an element to a countably directed lower set at an earlier stage whose trace records exactly the old elements below it. Iterating the lift yields a **finite** record for each element, even when the cardinal is singular.

## 2. Iterating countably directed lower sets

For a poset $`Q`$ write $`\mathcal D(Q)`$ for the nonempty lower sets $`I`$ in $`Q`$ such that every countable subset of $`I`$ has an upper bound **in** $`I`$. Order $`\mathcal D(Q)`$ by inclusion. Countable here includes finite.

**Lemma 1.** If $`Q`$ is wqo, then $`\mathcal D(Q)`$ is wqo, and for infinite $`Q`$ its cardinality is at most $`|Q|`$.

**Proof.** If $`I_0,I_1,\ldots`$ is a bad sequence in $`\mathcal D(Q)`$, choose $`x_{ij}\in I_i\setminus I_j`$ for each $`i<j`$. Within $`I_i`$ take a common upper bound $`x_i`$ of all $`x_{ij}`$ with $`j>i`$. Then $`x_i\not\le x_j`$ for $`i<j`$, since otherwise $`x_{ij}\le x_j\in I_j`$. This is impossible. The size estimate follows because the complement of any lower set of a wqo is generated upwards by finitely many minimal elements: well-foundedness gives the generators and the antichain condition gives finiteness. $`\square`$

Starting with $`P_0=P`$, put $`P_{n+1}=\mathcal D(P_n)`$ for $`n<\omega`$. By Lemma 1 all these posets are wqo. We work with levels kept distinct, so a member of $`P_{n+1}`$ is viewed as a subset of $`P_n`$ regardless of any accidental coincidences of underlying sets.

## 3. Small closed families and the projection

Write $`\uparrow_n F`$ for the upward closure of $`F`$ in $`P_n`$. A family $`S=(S^n)_{n<\omega}`$ with $`S^n\subseteq P_n`$ is **closed** for the following fixed rules. For every $`n`$ and finite $`F\subseteq S^n`$, including $`F=\varnothing`$, put

```math
 D=P_n\setminus\uparrow_n F.
```

* If $`D\in P_{n+1}`$, require $`D\in S^{n+1}`$.
* If $`D`$ is nonempty but not countably directed, require $`B_{n,F}\subseteq S^n`$, where $`B_{n,F}\subseteq D`$ is a prechosen countable subset having no upper bound in $`D`$.
* For $`D=\varnothing`$ there is no requirement.

Choose these witnesses once for all levels and applicable finite sets. Any starting family of total size at most an infinite cardinal $`\nu`$ has a closed extension of total size at most $`\nu`$: at each step apply the rules to every current finite set on every level, and take the union after $`\omega`$ steps. At most $`\nu`$ instances each adding at most countably many objects occur per step. The union is closed since every premise uses only finitely many elements. Likewise the union of any nonempty increasing chain of closed families is closed.

**Lemma 2.** For any closed family $`S`$, $`n<\omega`$ and $`x\in P_n`$, there exists $`D\in S^{n+1}`$ with

```math
 x\in D,\qquad D\cap S^n=(\downarrow_n x)\cap S^n. \qquad\text{(2)}
```

**Proof.** The set of $`u\in S^n`$ with $`u\not\le x`$ is upward closed **relative to $`S^n`$**. Its set $`F`$ of minimal elements is finite and generates it there since $`S^n`$ is wqo. Now take the ambient lower set $`D=P_n\setminus\uparrow_n F`$. No $`f\in F`$ lies below $`x`$, so $`x\in D`$, and the relative generation gives the trace equality in (2). If $`D`$ were not countably directed, the closure rule would put all of $`B_{n,F}`$ in $`S^n`$. Thus $`B_{n,F}\subseteq D\cap S^n`$, so every member is below $`x`$, an upper bound in $`D`$. This contradicts the choice of the witness. The first closure rule therefore gives $`D\in S^{n+1}`$. $`\square`$

The use of the next level is important. We do not need all lower sets to be wqo, and do not assume that the trace in (2) has a largest member.

## 4. The coloring

We prove (1) by induction on the cardinality $`\kappa`$ of $`P`$. The at most countable case uses singleton pieces with one constant coordinate each. Let $`\kappa`$ be uncountable, identified with its initial ordinal. Each $`P_n`$ has size at most $`\kappa`$ by Lemma 1, so enumerate the disjoint union of all levels in $`\kappa`$ steps.

Build an increasing continuous family $`(S_\alpha)_{\alpha\le\kappa}`$ of closed families. Start by closing the empty family; at each successor stage add the next object of the enumeration at its level and close; at a nonzero limit take the union. Then all levels are covered, and for every $`\alpha<\kappa`$ the total size of $`S_\alpha`$ is at most

```math
 \max(\aleph_0,|\alpha|)<\kappa.
```

Indeed the closure estimate gives the successor step, and at a limit there are at most $`|\alpha|`$ earlier families each of size at most that displayed bound. No regularity of $`\kappa`$ is needed.

An object $`x\in P_n`$ has **birth** the least $`\gamma`$ with $`x\in S_\gamma^n`$. This is zero or a successor $`\alpha+1<\kappa`$ by continuity. For each object of nonzero birth $`\alpha+1`$ choose, by Lemma 2 applied to $`S_\alpha`$,

```math
 D_x\in S_\alpha^{n+1},\qquad x\in D_x,\qquad
 D_x\cap S_\alpha^n=(\downarrow_n x)\cap S_\alpha^n.
```

In particular $`D_x`$ has strictly earlier birth. For $`x,y\in P_n`$ of respective births $`\alpha+1<\beta+1`$ we have the crucial implication

```math
 D_x\subseteq D_y\quad\Longrightarrow\quad x\le_{P_n}y. \qquad\text{(3)}
```

Indeed $`x\in D_x`$ and $`x\in S_\beta^n`$, so inclusion puts $`x`$ in the trace of $`D_y`$ where its members are below $`y`$.

On every layer $`S_{\alpha+1}^n\setminus S_\alpha^n`$ use the cardinal induction hypothesis to choose a countable local coloring with ordinal coordinates as in (1) for each color. Give each element its local color number $`k\in\mathbb N`$ and record the positive dimension $`d`$ for this local piece. The local coloring and coordinates can be entirely different at different levels and stages. To make all these choices from sets, replace each local coordinate by its rank in its well-ordered range. These ranks are below $`\kappa^+`$, since each layer has size less than $`\kappa`$.

Now define colors at all levels simultaneously by recursion on birth.

* At birth zero assign distinct terminal colors within each level, possible since $`S_0`$ is countable.
* At birth $`\alpha+1`$ assign the color consisting of the pair $`(k,d)`$ followed by the color of $`D_x`$ at the next level.

Colors are finite strings ending in a terminal symbol: an infinite continuation would strictly decrease birth ordinals forever. Thus there are only countably many colors, regardless of the ordinal lengths of the construction.

## 5. Verifying the stronger conclusion

Induct on color length, simultaneously for all levels $`n`$, to verify (1) on every fixed color class. Terminal colors give singletons. Take a nonterminal color $`(k,d)`$ followed by a fixed shorter string $`c`$. The objects $`D_x`$ have color $`c`$ in $`P_{n+1}`$. By the length induction they have a common finite list of ordinal coordinates reflecting inclusion. Use these coordinates of $`D_x`$ as the first part of the list for $`x`$.

For the other $`d`$ coordinates, let $`g_j(x)`$ be the $`j`$-th local coordinate for $`x`$ in its birth layer $`\alpha+1`$. Use the pair

```math
 (\alpha,g_j(x))
```

in lexicographic order, for each $`1\le j\le d`$. Each such coordinate is ordinal-valued after replacing the set of its possible pairs by the order type of that well-order.

Suppose all resulting coordinates for $`x`$ are at most the corresponding ones for $`y`$. The second part gives $`\alpha\le\beta`$ for their birth indices because $`d\ge1`$. If $`\alpha=\beta`$, they have the same local color in the same layer and all local coordinates compare, so $`x\le y`$. If $`\alpha<\beta`$, the first part gives $`D_x\subseteq D_y`$, whence $`x\le y`$ by (3). This proves (1), in particular at level zero, and completes the cardinal induction. $`\square`$

## 6. Better-quasi-ordering

A finite product of ordinals is bqo. We give the argument for the inherited orders directly. Recall the barrier definition [ABDP, Definitions 4.1, 4.4, 4.7–4.8]. A barrier $`B`$ is an infinite antichain under inclusion of finite subsets of $`\mathbb N`$ such that every infinite subset $`X`$ of its base $`\bigcup B`$ has an initial segment $`s(X)\in B`$ in the increasing enumeration. This segment is unique. Put $`X^-=X\setminus\{\min X\}`$. The pair $`s(X),s(X^-)`$ is a shift pair: $`s(X)\setminus\{\min X\}`$ is a proper initial segment of $`s(X^-)`$, since otherwise $`s(X^-)\subseteq s(X)`$, contradicting the antichain condition. A quasi-order is bqo if every map from every barrier has a shift pair on which its values are nondecreasing.

Suppose $`f:B\to C`$ is bad, meaning it has no such pair, for a piece satisfying (1). For every $`X`$ as above there must be a coordinate $`j`$ with

```math
 h_j(f(s(X)))>h_j(f(s(X^-))).
```

Color $`X`$ by the first such $`j`$. This is a finite continuous coloring, since the decision uses only finitely many initial entries. By the infinite Ramsey theorem for open sets [GP], there is an infinite subset of the base on all of whose infinite subsets this coordinate is fixed. Indeed, identify the base in order with $`\mathbb N`$ and successively thin to decide each of the finitely many open color classes. Repeatedly deleting the least element now gives an infinite strict descent of ordinals, impossible. Thus the inherited order of each piece is bqo.

For a quasi-order pass first to the quotient by mutual comparability ($`x\sim y`$ iff $`x\le y`$ and $`y\le x`$). The quotient is a wqo poset; pull back its colors and coordinates. Implication (1) still holds, so the same bqo conclusion follows.

This proves the decomposition conjecture. It does not assert that a countable union of bqos is bqo or answer the separate question on generating poset algebras.

## References

* [A] U. Abraham, [Poset algebras over well quasi-ordered posets](https://publications.mfo.de/bitstream/handle/mfo/2929/OWR_2005_55.pdf?isAllowed=y&sequence=1#page=48), Oberwolfach Report 55/2005, pp. 3167–3168, question (1).
* [PS] M. Pouzet and N. Sauer, [From well-quasi-ordered sets to better-quasi-ordered sets](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v13i1r101/pdf/#page=4), Electronic Journal of Combinatorics 13 (2006), R101, Theorem 1.6, Problem 1.8 and reference 4.
* [ABK] U. Abraham, R. Bonnet and W. Kubiś, [Poset algebras over well quasi-ordered posets](https://arxiv.org/pdf/math/0702585#page=5), 2007 preprint, p. 5, first conjecture; Algebra Universalis 58 (2008), 263–286.
* [AP] R. Assous and M. Pouzet, [Jónsson posets](https://arxiv.org/pdf/1712.09442#page=21), §5, Conjecture 40 and the next paragraph.
* [P] M. Pouzet, [Hereditary classes and better quasi-ordering](https://algos2020.loria.fr/wp-content/uploads/2020/08/openprob-27-18h-maurice-pouzet.pdf#page=21), ALGOS 2020, slide 21.
* [ABDP] U. Abraham, R. Bonnet, M. Džamonja and M. Pouzet, [On the ABK Conjecture, alpha-well Quasi Orders and Dress-Schiffels Product](https://arxiv.org/pdf/2303.11451#page=2), arXiv:2303.11451v3, Conjecture 1.4 and the following paragraph, §§IV, VIII–IX. See also U. Abraham, R. Bonnet and M. Pouzet, [journal article](https://doi.org/10.1016/j.topol.2025.109502), Topology and its Applications 379 (2026), 109502.
* [GP] F. Galvin and K. Prikry, [Borel sets and Ramsey's theorem](https://doi.org/10.2307/2272055), Journal of Symbolic Logic 38 (1973), 193–198, Theorem 2.

## Reviewed companion from the December campaign

Cold-read lead and principal closure dependency. Positive-generation class B differs from σ-BQO. Induced heredity by finite minima positive retraction; B-indexed lex sums via ordinal sum of padded fibers and clamp, product monotone image; finite ordered structure lift by sequential slotwise free Boolean extension with deletion compatibility and reverse order recovery of generators, B-labeled words/trees via classical bqo closure. Dress–Schiffels arbitrary B-index/fibers monotone surjection from distinct-index subwords: maximal disagreement i cannot match higher j because finite-support chase forces infinite upward chain. ABK 2008 theorem covers bqo indices, ABDP 2023 covers σ-bqo and α-wqo DS ordinary orders, not positive generating lattice. See [abraham-bonnet-kubis-dress-schiffels-positive-generation](supporting/abraham-bonnet-kubis-dress-schiffels-positive-generation.md); [abraham-bonnet-kubis-positive-bqo-generation-closure](supporting/abraham-bonnet-kubis-positive-bqo-generation-closure.md).
