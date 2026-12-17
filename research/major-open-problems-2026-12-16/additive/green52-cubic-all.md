# Bounded linear coloring from arbitrary boundedly many Boolean cubics

Let $V$ be a finite-dimensional binary vector space, $f:V\to\mathbf F_2^m$, and put
$$
 D(f)=\{s\in V:f(x+s)\ne f(x)\text{ for all }x\in V\}.
$$

**Theorem.** For every fixed $m$ there is $C_m<\infty$ such that if every coordinate of $f$ has Boolean degree at most three, a linear subspace of codimension at most $C_m$ misses $D(f)$.

Thus a cubelike graph admitting a proper coloring by a bounded number of Boolean cubics admits a bounded linear coloring. Also the graph $A$ of any such $f$ in $V\times\mathbf F_2^m$ has $A+A$ containing a linear subspace of codimension at most $C_m$: apply the theorem to $(x,y)\mapsto f(x)+y$, whose complement of $D$ is $A+A$. These graphs have additive complements of size $2^m$. More generally if $A+T=V$ and a choice of covering translate $t(x)\in T$ with $x+t(x)\in A$ is coded injectively on $T$ by such cubic bits, its same-color shifts belong to $A+A$.

This addresses a restricted family in [Ben Green's Problem 52](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26). It neither proves bounded codimension for arbitrary bounded complements nor assumes all proper colorings have cubic codings. [L. Eriksson's quadratic four-color theorem](https://airr.science/papers/ARR-2026-0RCV4Y668A971V69/versions/v1/) obtains the much sharper codimension two under its hypotheses. The bounds here are very large.

## 1. Overview and quadratic derivatives

Write $\Delta_s h(x)=h(x+s)+h(x)$. For quadratic Boolean $p$ its polar $B(t,u)=\Delta_t\Delta_u p$ is alternating bilinear, of even rank $r$. Its period space $\{t:\Delta_t p\equiv0\}$ is either the whole polar radical or a hyperplane therein, since on the radical $\Delta_t p=p(t)+p(0)$ is a sign exponent linear in $t$. Write $e(p)$ for the codimension of the period space: $r$ or $r+1$ respectively. This number never increases on restriction to a subspace. By squaring the bias and averaging the derivatives,
$$
 |\mathbb E(-1)^p|=\begin{cases}
  2^{-e(p)/2},&e(p)\ \text{even},\\
  0,&e(p)\ \text{odd}.
 \end{cases}
$$
In the even case $p$ factors through the row space $P=\operatorname{im}(t\mapsto B(t,-))\subset V^*$, in the sense that it depends only on the evaluations of forms in $P$.

Consider a bad shift $s\in D(f)$. For each nonzero $a\in\mathbf F_2^m$ write $p_{a,s}=\Delta_s(a\cdot f)$. The indices with $e(p_{a,s})$ even and at most $6m$ are called significant. Their derivatives have **no simultaneous zero**. Indeed if solvable, the event of vanishing of all significant derivatives has probability at least $2^{-2m}$. Its indicator is a nonzero Boolean polynomial of degree at most $2m$ by multiplying $1+p_{a,s}$ for a basis of the span of the significant indices chosen among them. A nonzero multilinear polynomial of degree $d$ is nonzero on at least fraction $2^{-d}$, by fixing variables outside a highest-degree monomial arbitrarily. Character orthogonality now shows that the contribution from that span to
$$
 \Pr(\Delta_s f=0)=2^{-m}\sum_a\mathbb E(-1)^{p_{a,s}}
$$
is at least $2^{-2m}$ times the proportion of indices in the span. The normalized contribution from outside the span has absolute value at most $2^{-3m-1}$, smaller than the inside lower bound $2^{-3m}$. This proves the claimed incompatibility with threshold $6m$.

The proof has two steps. First, bounded-rank contractions of a trilinear form admit simultaneous sparse descriptions (§2). Second, sparse translation differences can be killed by boundedly many linear tests (§§3–5). The branching over significant indices is made precise in §6.

## 2. Sparse atoms for bounded-rank contractions

Let $\omega$ be any alternating trilinear form on $V$, and $S\subset V$ a spanning set. Suppose $B_s=\omega(s,-,-)$ has rank at most $d$ for each $s\in S$, with $d\ge2$ fixed. For any plane $R\subset V^*$ (dimension two), its atom $B_R$ is the alternating form $a\otimes b+b\otimes a$ for any basis $a,b$ of $R$, independent of the basis over $\mathbf F_2$.

**Lemma.** Each $B_s$, $s\in S$, can be written as a sum of atoms on planes in direct sum, with the following simultaneous property: each $t\in S$ activates only $O_d(1)$ distinct planes used anywhere, meaning planes $R$ with $R(t)\ne0$.

Put $P_s=\operatorname{im}B_s\subset V^*$. Its natural nondegenerate alternating form $\beta_s$ is specified by
$$
 \beta_s(\ell,B_s(t,-))=\ell(t)\quad(\ell\in P_s).
$$
This is well defined since $P_s$ is the annihilator of the radical of $B_s$. Symmetry in characteristic two gives
$$
 B_s(t,-)=B_t(s,-)\in P_s\cap P_t. \tag{1}
$$
A sunflower of row spaces consists of distinct $P_{s_i}$ pairwise intersecting in the same subspace $R$, the center. For any $t\in V$ with $\operatorname{rank} B_t\le b$, all but at most $2^b$ petals satisfy $B_{s_i}(t,-)\in R$, since any nonzero vector outside $R$ in $P_t$ belongs to at most one petal. Choose $\dim R$ elements of $S$ inducing a basis of $R^*$ by evaluation, and let $L$ be their span. On all but at most $d2^d$ petals,
$$
 B_{s_i}(L,-)=R,\qquad \beta_{s_i}|_R\ \text{is nondegenerate}. \tag{2}
$$
Indeed the images of the chosen elements lie in $R$ and pair against it by independent evaluations. Note $\operatorname{rank} B_v\le d^2$ for all $v\in L$.

Set $m_0=1+2^{d^2}+d2^d$, $M=1+m_0 2^d$. Call a subspace popular if it is the center of some sunflower of at least $M$ petals. For each $s$ consider all popular $T\subset P_s$ nondegenerate for $\beta_s$. They have orthogonal projections $E_T$ in $(P_s,\beta_s)$ (projection onto $T$ along its orthogonal complement). Keep those $E_T$ commuting with every projection in this list. Split $P_s$ into joint eigenspaces of the kept projections; these are mutually orthogonal and nondegenerate, since the projections are commuting self-adjoint idempotents. Split these spaces further into orthogonal nondegenerate planes by the elementary symplectic basis construction. This decomposes $B_s$ as the desired direct sum of atoms by inverting the orthogonal pairing. In particular every kept $T$ is the sum of some of these planes.

**Claim.** In any sunflower with at least $M$ petals and center $R$, all but $O_d(1)$ petals keep $E_R$.

Start with the petals satisfying (2). For any exception choose a popular nondegenerate $T_i\subset P_{s_i}$ with projection not commuting with $E_R$. Write $U_i=R\cap T_i$. There is $v_i\in L$ annihilated by $U_i$ but not by $T_i$. Otherwise $E_R T_i\subset U_i$: for every $v\in L$ annihilated by $U_i$ and $\ell\in T_i$,
$$
 (E_R\ell)(v)=\beta_{s_i}(E_R\ell,B_{s_i}(v,-))=\ell(v)=0,
$$
and evaluations on $L$ give the full dual of $R$. Hence $E_R$ would preserve $T_i$ and, by self-adjointness, its orthogonal complement, contradicting noncommutation.

There are boundedly many choices for $(U_i,v_i)$ in $R,L$. If more than $m_0 2^d$ exceptions have the same $(U,v)$, their distinct planes or higher-dimensional spaces $T_i$ intersect pairwise exactly in $U$ (each contains something outside $R$). Greedily choose $m_0$ row spaces $Q_j=P_{u_j}$ through distinct such $T_i$ with pairwise intersection exactly $U$. At each choice, the previous spaces have fewer than $m_0 2^d$ vectors outside $U$, each ruling out at most one $T_i$; choose a surviving $T_i$, then a petal of its popular sunflower avoiding those vectors, possible since each is outside $T_i$ and rules out at most one of $M$ petals. Now (2), applied to this new sunflower, makes $U$ nondegenerate on all but $d2^d$ of its petals; also $B_{u_j}(v,-)\in U$ for all but $2^{d^2}$. On a petal satisfying both, $v$ annihilates $U$, so $B_{u_j}(v,-)=0$, contradicting that $v$ does not annihilate the contained $T_i$. This proves the claim.

Finally fix $t\in S$. For each distinct activated plane $A$ choose a row $P_s$ in whose decomposition it occurs. Then $B_s(t,-)\ne0$ by the direct sum, and it lies in $P_t$. If there are arbitrarily many such $A$, take arbitrarily many with the same nonzero $B_s(t,-)=\ell$, then distinct row spaces (each contains boundedly many planes). The finite sunflower lemma on sets of at most $2^d$ nonzero vectors gives a sunflower of any prescribed constant size, whose center $R$ contains $\ell$. On every petal keeping $E_R$, every activated summand lies in $R$ because $B_s(t,-)=\ell\in R$ and the summands are in direct sum. This allows boundedly many distinct planes; all other petals number $O_d(1)$, contradiction. This proves the lemma.

Here and below the elementary sunflower lemma is enough: a $k$-uniform family without a sunflower of $m$ sets has size at most $k!(m-1)^k$; induct using the hitting set of size $k(m-1)$ from a maximal disjoint family, deleting a most frequent point.

## 3. Sparse difference lemma: states and chunks

The next lemma is independent of the trilinear argument. All structures are finite. Let $I$ be a set of letters, $M=(\mathbf F_2^2)^I$, and $\alpha:V\to M$ linear with image $W$. Write $Y$ for a fixed finite binary vector space, $F:V\to Y$ an arbitrary function, and $S_0\subseteq V$ any set. Assume for each $s\in S_0$ that
$$
 \Delta_s F(x)=c_s+q_s(\alpha x),\qquad q_s(z)=\sum_{i\in I}q_{s,i}(z_i),\quad q_{s,i}(0)=0. \tag{3}
$$
Put $a_s=\alpha s$. Require that the letter support of $a_s$ and that of $q_s$ (letters carrying a nonzero summand) be disjoint, and their union have size at most $K$, a constant. We may take $K\ge1$.

**Sparse difference lemma.** There is a linear subspace of codimension bounded only in terms of $K,|Y|$ such that every $s\in S_0$ lying in that subspace satisfies $\Delta_s F(x)=0$ for some $x\in V$. No spanning assumption on $S_0$ is needed.

Enlarge $W$ to $W^+$, the common kernel in $M$ of the functionals vanishing on $W$ and supported on at most $2K$ letters. On any set of at most $2K$ letters the projections of $W^+$ and $W$ coincide, by linear separation.

A chunk $d=(a_d,q_d)$ is the restriction of one of the pairs $(a_s,q_s)$ to a nonempty subset of its joint support, zero elsewhere. Its support is denoted $I_d$. When $a_d\in W^+$, the map
$$
 T_d:(z,y)\mapsto(z+a_d,y+q_d(z))
$$
is an involution on $W^+\times Y$ by disjointness. For full pairs these involutions commute: the equality
$$
 q_d(z+a_e)+q_d(z)=q_e(z+a_d)+q_e(z) \tag{4}
$$
holds on $W$ by commutation of differences, and uses at most $2K$ letters. Empty full pairs can be omitted. More generally (4) only uses the intersection of supports, by the separated sum in (3).

Starting from the full pairs, partition each into chunks on disjoint supports, keeping all chunk activations in $W^+$ and all chunk maps commuting pairwise, until no further splitting of a single chunk preserves these requirements. This terminates by finiteness. We regard identical chunks as one type when counting distinct chunks.

**Bounded incidence.** Each letter occurs in only boundedly many distinct resulting chunks. Otherwise by the sunflower lemma there exist arbitrarily many distinct supports with common nonempty center $J$ containing that letter, with identical data on $J$. Here the number of decorations on each support is bounded, so one can pass to equal-sized supports and then to a large subfamily with the same restriction on the center. Take more than $2K$ petals. The common restriction to $J$ itself has activation in $W^+$: for each defining functional choose a petal avoiding its support outside $J$. It commutes with every current chunk by the same reasoning, taking a petal avoiding the chunk outside $J$ and using (4). A petal can therefore be split into this common restriction and its nonempty complement. The complement activation is in $W^+$ by addition, its commutation with old chunks follows by subtracting (4) for the common restriction from the full petal, and the two new chunks commute by disjointness. This contradicts termination.

## 4. Normalizing the constants

Let $\mathcal D$ be the resulting set of distinct chunks, and $W_0\subseteq W^+$ the span of their activations. The $T_d$ give an action of the binary vector space with basis $\mathcal D$ on $W_0\times Y$. Any word with zero total activation acts by $(z,y)\mapsto(z,y+g(z))$, where $g$ is constant on $W_0$ by commutation with all $T_d$. The corresponding constants define a linear map on the kernel of the activation map. Extend linearly to the full word space, writing its basis values as $C_d$. Thus for the corrected commuting involutions
$$
 \widetilde T_d:(z,y)\mapsto(z+a_d,y+C_d+q_d(z))
$$
every zero-activation word acts identically on $W_0\times Y$.

For $s\in S_0$ let $\mathcal D_s$ be its partition. Since these chunks have disjoint support, their corrected product has increment $\sum_{d\in\mathcal D_s}C_d+q_s(z)$ in $Y$. There is a linear map $\lambda:V\to Y$ with
$$
 \lambda(s)=c_s+\sum_{d\in\mathcal D_s}C_d\qquad(s\in S_0). \tag{5}
$$
Indeed for a relation $\sum s_j=0$, successively translating $0\in V$ by the $s_j$ gives zero sum of actual increments by (3). The corresponding corrected products starting at $z=0$ encounter exactly the same successive $z$ states and also give zero sum by their zero total activation. Subtract and extend linearly. This includes empty supports.

## 5. Coloring and lifting the local instructions

Make a graph on letters by joining distinct letters in the same chunk. It has bounded degree by bounded incidence. First color the letters by $\chi_0$ so distinct vertices at distance at most $4K+4$ have different colors, possible by greedy coloring of the graph power. Iteratively refine: $\chi_{j+1}(i)$ records the previous color and the isomorphism type of the rooted closed neighborhood of $i$ (radius one) with previous colors, including all chunks containing $i$ and their letterwise data $(a_{d,k},q_{d,k})$ at every letter in that chunk, and **the constant $C_d$**. Every such chunk fits in the neighborhood. At each fixed depth the palette remains bounded. The defining property is that a match of colors at level $j+1$ allows transplanting any chunk through one vertex to a chunk through the other, matching all its data and the colors at level $j$.

Take $N=K(K+1)$. Besides $\lambda(s)=0$, impose the following boundedly many linear conditions on $s\in V$:
$$
 \sum_{i:\chi_N(i)=b}(\alpha s)_i=0\qquad\text{for every color }b. \tag{6}
$$
Fix $s\in S_0$ satisfying them, write $X=\bigcup_{d\in\mathcal D_s} I_d$ with $|X|\le K$. Empty $X$ is immediate. On $X$ at most $K-1$ of the refinements strictly split a color class. There are thus levels $j,\ldots,j+K+1\le N$ giving the identical color partition of $X$ (use $K$ consecutive blocks of $K+1$ steps). Call $\chi_j$ on $X$ the working colors. Their activation totals vanish by (6).

Order the chunks of $\mathcal D_s$, keeping the chunks in each connected component of the graph induced on $X$ consecutive. This is possible since each chunk support is a clique. For $i\in I_d$ prescribe the value
$$
 z_i^*=\sum_{e\text{ earlier than }d}\ \sum_{k\in I_e:\chi_j(k)=\chi_j(i)} (a_e)_k. \tag{7}
$$
We verify two assertions.

**(a) The prescription comes from $W$.** In each connected component $P$ of $X$ all base colors are distinct since its diameter is at most $K-1$. Thus only chunks from earlier components contribute in (7). For each earlier chunk $e$ having a working-color match to $P$, transplant it once, using such a match. This preserves at least level $j$ colors because the match also holds one level higher. On $P$ the copy uses precisely the letters matching $e$: every matched letter must land at the right location by uniqueness of the base color within distance $K+1$ of the root, and a copied letter landing in $P$ must be a working-color match. No letter of this copy lies in another component of $X$, since all are equal or adjacent to the matched vertex. Summing the copied activations in $W_0$ over components and earlier chunks therefore realizes exactly (7) on $X$. Since $|X|\le K$, a vector of $W$ has the same projection.

**(b) At this prescription the corrected increments sum to zero.** For this assertion group the chunks differently: join chunks if they share a working color, and treat each connected group separately. Each group can be copied into a single actual neighborhood of radius $K+1$ so that letters from the original supports coincide in the copies **exactly** when their working colors agree. To see this, root a spanning tree of the at most $K$ chunks in the group. Leave the root chunk in place and transplant each child through a working-color match with its parent's copy. Inductively at depth $h$ the copy of every letter retains its original color at least up to level $j+K+1-h$: the original match held through level $j+K+1$, and each transplant loses at most one level. Every copied letter is within distance $K+1$ of a fixed letter of the root, since chunk supports are cliques with the chosen shared vertices. Consequently equal working colors force identical copied letters by uniqueness of base colors there, while different working colors cannot be identified since the copies retain level $j$. Repeated copies of an identical chunk are allowed as occurrences in a word.

Each group now has total activation zero on its copied letters by (6), since no working color is shared with another group. Apply its corrected involutions in the original order starting at $z=0$. They give zero total increment by §4, and the states seen on the respective supports are precisely (7), with all local data and constants preserved. Summing over the groups gives
$$
 \sum_{d\in\mathcal D_s}\big(C_d+q_d(z^*)\big)=0.
$$
By (a) choose $x\in V$ with $(\alpha x)|_X=z^*$. By (5), $\lambda(s)=0$ and (3), this gives $\Delta_s F(x)=0$. This proves the sparse difference lemma.

## 6. Application to cubics and the restriction step

Partition $D(f)$ by the vector of integers
$$
 \big(\min(e(p_{a,s}),6m+1)\big)_{a\ne0}.
$$
For each class $S$, restrict $f$ and the domain to $V'=\langle S\rangle$. All shifts of $S$ remain bad shifts in this restriction. Partition $S$ again by the new vector. On each subclass whose vector has decreased, recurse with this subclass and the restricted coloring. There are at most $(2^m-1)(6m+1)$ strict decreases along any branch, and the number of possible subclasses per node is bounded in terms of $m$ alone. The unchanged subclass $S_0$ is handled immediately as follows, **without** assuming it spans $V'$.

Take $F$ to be the vector of scalar functions $a\cdot f|_{V'}$ for all significant indices in the original class, the same significant indices on $S_0$ after restriction. For each of these indices the third derivative of its cubic Boolean function is an alternating trilinear form on $V'$, as is seen on squarefree monomials. Its contraction at $s$ is precisely the polar of the corresponding derivative. It has rank at most $6m$ on the **whole spanning class $S$**, whether or not a shift belongs to $S_0$. Thus §2 applies to each of these forms.

Use one separate letter in $\alpha$ for each plane used by each such scalar index, evaluating a fixed ordered basis of the plane. Every $s\in S_0$ activates boundedly many letters by §2. For $s\in S_0$ the derivative at each significant index still has even essential dimension, hence factors through the corresponding $P_s$. Splitting into atoms, it has the form constant plus a sum of functions of single letters for its selected planes: subtract the sum of the products of the two basis evaluations on each selected plane to kill the polar, leaving an affine function with linear part in $P_s$, hence splitting by the direct sum. All these selected letters are inactive at $s$, since $B_s(s,-)=0$ by alternation. This gives exactly (3) with bounded $K$ in terms of $m$.

The sparse difference lemma gives a bounded-codimension subspace of $V'$ missing $S_0$: otherwise the significant derivatives would have a simultaneous zero for such a shift, contrary to §1 in the restricted space. Extend the defining functionals arbitrarily to the original space and intersect their kernels over all branches. There are boundedly many functionals in terms of $m$ alone, proving the theorem. $\square$

## 7. A single cell, and every nonempty cell

In fact the preceding theorem gives the stronger single-cell statement in [Green's Problem 53](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26) for cubic colorings. **Every nonempty cell $A_c=\{x:f(x)=c\}$ has $A_c+A_c$ containing a linear subspace of bounded codimension.** These subspaces can be made the same by intersection over at most $2^m$ cells. Thus this conclusion also holds for any partition coarsening such a cubic factor. It does not treat arbitrary partitions.

Fix a nonempty cell and translate the domain so $f(0)=c$, harmless since equal-set sumsets are translation invariant in characteristic two. Let $m\ge1$ and fix $\delta=2^{-3m-2}$. We first restrict the domain to a subspace of codimension bounded in $m$ such that every nonconstant scalar combination $h=a\cdot f$ is either

* quadratic with polar rank at least $r=6m+4$, or
* cubic with $|\mathbb E(-1)^{h+q}|\le\delta$ for every quadratic or lower-degree $q$.

Indeed any affine or low-rank quadratic combination can be made constant by restricting to its period space. If a cubic violates the bias condition for some $q$, we can make it quadratic on bounded codimension as follows. Squaring the bias shows that at least fraction $\alpha=\delta^2/2$ of the shifts $s$ have derivative bias of $h+q$ of absolute value at least $\delta^2/2$. For this set $S$, the polar ranks of the derivatives are bounded by $D=\lceil 2\log_2(2/\delta^2)\rceil$. These polars are the contractions $B_s$ of the third derivative of $h$.

The elementary Bogolyubov argument gives a subspace $U\subset 4S$ of bounded codimension. To see it, with normalized Fourier coefficients and $\rho=|S|/|V|$, annihilate the characters with $|\widehat{1_S}|\ge\rho^{3/2}/2$, numbering at most $4/\rho^2$ by Parseval. On that subspace the retained fourth powers include $\rho^4$, while the sum of omitted fourth powers is at most $\rho^4/4$, so the fourfold convolution is positive there. Thus all $B_s$, $s\in U$, have rank at most $4D$. Starting in $U$, whenever the third derivative is nonzero choose $a,b,c'$ in the current space with trilinear value one and restrict to the common radical of their three contractions, costing at most $12D$ dimensions. Distinct chosen triples have zero mixed trilinear values, so the contraction by the sum of all the $a$'s has rank at least twice the number of triples, as seen on all the $b,c'$ pairs. Hence at most $2D$ steps are possible. The resulting subspace makes $h$ quadratic. This proves the claimed restriction procedure, since every step lowers the degree of some combination without increasing any degree; there are at most $3(2^m-1)$ decreases.

On this restricted space apply the theorem to obtain $H$ such that for each $s\in H$ the event $\Delta_s f(x)=0$ is nonempty, hence has probability at least $2^{-2m}$ by §1. For each nonconstant quadratic combination $h$ fix a dimension-$r$ subspace where its polar is nondegenerate. Impose on $s\in H$ the further linear conditions that the polar of each $\Delta_s f_i$ vanish on each of these fixed subspaces (on pairs of basis vectors). These are boundedly many conditions since third derivatives are trilinear. Consequently for every nonconstant $h=a\cdot f$ and every $b\in\mathbf F_2^m$ we have
$$
 |\mathbb E_x(-1)^{h(x)+b\cdot\Delta_s f(x)}|\le\delta:
$$
for cubic $h$ this is the bias condition, while for a quadratic the protected polar restriction gives rank at least $r$.

Expand the joint probability of $f(x)=c$ and $\Delta_s f(x)=0$ by characters. The terms indexed by $a$ with $a\cdot f$ constant contribute in total at least $2^{-m}\cdot 2^{-2m}$, since each such constant equals $a\cdot c$ and the remaining $b$-sum gives the probability of the derivative event. The total absolute contribution of all other terms is at most $\delta$. Thus each $s$ in the final bounded-codimension subspace is the sum of two elements of $A_c$, as claimed. $\square$
