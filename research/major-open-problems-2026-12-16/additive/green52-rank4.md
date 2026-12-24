# Low contractions of alternating 3-forms and cubic eight-colorings

Let $\omega$ be an alternating trilinear form on a finite-dimensional binary vector space $V$. Put $B_s=\omega(s,-,-)$ and let
$$
 S=\{s\in V:\operatorname{rk}B_s\le4\}.
$$
**Theorem.** $S$ can be covered by an absolute bounded number of linear subspaces on each of which $\omega$ vanishes identically.

This is a structural extension of the rank-two covering lemma in the cubic four-color note. It implies a bounded linear codimension for cubelike graphs admitting eight-colorings by Boolean cubics; see §5 for exact scope and the limitation of this approach. Constants are very large.

## 1. Row spaces and popular planes

Restrict to the span of $S$, then if needed enlarge $S$ to the full low-rank locus for that restriction. This can only help, and now $S$ spans $V$. Write
$$
 P_s=\operatorname{im}(t\mapsto B_s(t,-))\subset V^*.
$$
It has dimension $0,2$ or $4$ for $s\in S$, with its natural nondegenerate alternating form $\beta_s$ defined by
$$
 \beta_s(\ell,B_s(t,-))=\ell(t)\qquad(\ell\in P_s).
$$
Indeed $P_s$ is the annihilator of the radical of $B_s$. Symmetry of an alternating trilinear form in characteristic two gives the key identity
$$
 B_s(t,-)=B_t(s,-)\in P_s\cap P_t. \tag{1}
$$

A sunflower here is a family of distinct row spaces $P_{s_i}$ pairwise intersecting in exactly the same subspace $R$ (its center). For any $t\in S$, all but at most 15 petals satisfy $B_{s_i}(t,-)\in R$, by (1): each of the at most 15 nonzero vectors of $P_t$ outside $R$ belongs to at most one petal. In particular at most $15^2=225$ petals can have $\beta_{s_i}$ degenerate on $R$: for each nonzero $\ell\in R$, choose $t\in S$ detecting it, so $\ell(t)=1$; if $\ell$ is radical on $R$ then that petal is exceptional for $t$. If $R$ is a line the sharper count is 15. Consequently every sunflower with nonzero center and at least 1000 petals has center a plane (a two-dimensional space): the center has dimension at most three, and odd-dimensional centers would be degenerate for all petals.

Call a plane **popular** if it is the center of some sunflower of at least 1000 petals. A fixed nonzero $\ell$ lies in at most 225 popular planes. Otherwise greedily form a 16-petal sunflower centered on its line. At each step choose a popular plane through $\ell$ disjoint from the previous spaces outside that line; at most $15\cdot15$ candidate planes are ruled out since each nonzero vector outside the line determines a unique plane with $\ell$. From the 1000 petals through this new plane choose one avoiding all previous spaces outside the line; again at most 225 choices are ruled out. This contradicts the line count. Moreover for each $t\in S$ at most $15\cdot225=3375$ popular planes $R$ have $R(t)\ne0$, meaning some $\ell\in R$ has $\ell(t)\ne0$. Indeed a petal through $R$ satisfies $B_{s_i}(t,-)\in R$, and the detection implies this vector is nonzero, so $R$ meets $P_t$ nontrivially.

## 2. A sparse splitting of the contractions

For a plane $R$ let $B_R$ now denote the unique alternating bilinear form on $V$ with image $R$: for a basis $a,b$ of $R$ this is $a\otimes b+b\otimes a$. We call such planes atoms. Label every $s\in S$ by a set $D(s)$ of at most two atoms such that
$$
 B_s=\sum_{R\in D(s)}B_R,\qquad P_s=\bigoplus_{R\in D(s)} R. \tag{2}
$$
Use no atoms at rank zero and $P_s$ alone at rank two. At rank four choose a popular plane $R\subset P_s$ nondegenerate for $\beta_s$ whenever possible, otherwise any nondegenerate plane. Take the two summands $R$ and its $\beta_s$-orthogonal complement in $P_s$. This gives (2) by decomposing the inverse alternating pairing along the orthogonal sum. Only chosen atoms, not arbitrary planes, will be used from now on.

In any sunflower with **nonzero** center $R$ and at least $10^4$ petals, all but at most 7005 of the given shifts have $R$ among their atoms. Indeed $R$ is a popular plane; choose $t_1,t_2\in S$ giving two independent evaluations on $R$, possible because $S$ spans $V$. Omit at most 225 petals degenerate on $R$ and at most 30 failing $B_{s_i}(t_j,-)\in R$ for either $j$. For any remaining rank-four petal the first chosen summand $R_i$ is popular. The $R_i\ne R$ are distinct among these petals, so omit at most $2\cdot3375$ more where $R_i\ne R$ and $R_i(t_j)\ne0$ for some $j$. On each remaining petal with $R_i\ne R$, both $B_{s_i}(t_j,-)$ are orthogonal to $R_i$ and span $R$ (by the independent evaluations). Thus the complementary summand is exactly $R$. Rank-two petals, if present, already have this atom.

There is an absolute $C$ such that

* every nonzero $\ell\in V^*$ lies in at most $C$ distinct chosen atoms;
* every $t\in S$ activates at most $15C$ distinct chosen atoms, i.e. those $U$ with $U(t)\ne0$.

For the first claim take distinct atoms $U_i$ containing $\ell$, choosing one label containing each. Each row space contains at most 64 planes. If there are sufficiently many, the finite sunflower lemma on the sets of 3 or 15 nonzero vectors in distinct row spaces gives $10^4$ petals with common center containing $\ell$. The preceding paragraph forces almost all $U_i$ in that sunflower to be the very same center, by the direct sum in (2), a contradiction. For the second claim again choose a label for each activated $U_i$. Each $B_{s_i}(t,-)$ is nonzero by (2), so take a subfamily with the same such vector $\ell\in P_t$, losing at most a factor 15. The same sunflower argument works: on petals with the center as one summand the *only* active atom is the center because $\ell$ lies in it. For example $C=128\cdot15!\cdot(10^4)^{15}$ suffices by the elementary sunflower bound $k!(m-1)^k$ for uniform $k$-sets with no $m$-sunflower. That bound follows by taking a maximal disjoint subfamily: unless there are $m$ disjoint sets, its union has at most $k(m-1)$ elements and hits every set; delete a common point of the most frequent subfamily and induct.

## 3. Large components force pairwise interactions

Introduce one dummy vertex $0$ representing the zero space and zero form. Each two-atom label is an edge of a graph on the atoms together with $0$; each one-atom label is paired with $0$ to give an edge. Ignore empty labels. For vertices $U,W$ of a common connected component there exists $t_{UW}\in S$ such that
$$
 B_{t_{UW}}= B_U+B_W: \tag{3}
$$
sum the shifts along a path. This contraction has rank at most four, even when the path is long. We do not require its chosen label to be this particular pair. For any chosen atom $R$ put $r_R(t)=B_R(t,-)$. This depends only on $B_t$: if $B_v=0$, (1) gives $B_s(v,-)=0$ for all $s$, so (2) implies $B_R(v,-)=0$ for each atom. Hence the values $r_R(t_{UW})$ satisfy the exact telescoping identity along any concatenation of pairs. Take $r_0=0$.

Call components with more than $100C$ vertices large. If $R$ belongs to a large component, then for every $t\in S$,
$$
 r_R(t)\in R\cap P_t. \tag{4}
$$
Indeed choose another vertex $R'$ of the component not activated by $t$, possible by §2. Then $r_R(t)=B_{t_{RR'}}(t,-)\in P_t$.

For $R,U$ in large components, not necessarily the same component, define
$$
 d(R,U)=r_R(t_{UU'})
$$
where $U'$ is any different vertex of $U$'s component disjoint from the space $R+U$. Such a vertex exists by §2, since this space has at most 15 nonzero vectors. By (4) and (3),
$$
 d(R,U)\in R\cap(U+U')\subseteq R\cap U.
$$
The value does not depend on $U'$. For two eligible choices $P,Q$, choose $Z$ in the same component disjoint from both $R+P$ and $R+Q$ and distinct from $P,Q$. Then $r_R(t_{PZ})\in R\cap(P+Z)=0$ and likewise for $Q$, proving independence by telescoping. Also $d(R,R)=0$: if $R\ne0$, the alternating identity $(B_R+B_{R'})(t_{RR'},-)=0$ and $R\cap R'=0$ give this. Finally by taking a common auxiliary vertex disjoint from both $R+U$ and $R+W$ we have
$$
 r_R(t_{UW})=d(R,U)+d(R,W). \tag{5}
$$
All these assertions include the dummy with zero values wherever it appears.

## 4. Coloring

Color the low shifts in three separate palettes according to empty label, edge in a small component, or edge in a large component.

For small components color the labels themselves, joining two labels if their representatives have $B_s(t,-)\ne0$. This is independent of representatives by (1); equal labels do not conflict. For a fixed $s$ a conflicting $t$ must carry an atom activated by $s$, since $B_t(s,-)\ne0$. There are at most $15C$ such atoms, each in at most $100C$ small-component edges. Greedy coloring therefore costs boundedly many colors and $\omega$ is zero on monochromatic triples.

For large components color the *vertices* of the atom graph by a proper coloring of the square of the **intersection graph** (not the label graph): two distinct atoms meeting nontrivially are adjacent in the intersection graph. The dummy is isolated. The degree is bounded by $3C$ by §2, so the square has bounded degree too. Color each shift by the unordered pair of its two vertex colors, allowing repetitions. Suppose $s,t,u$ are monochromatic and $B_R(t,u)\ne0$ for an atom $R$ of $s$. Both $r_R(t),r_R(u)$ are nonzero. By (5) each of $t,u$ must therefore carry a distinct-from-$R$ neighbor of $R$ in the intersection graph. Such a neighbor cannot have $R$'s color. The common color pair thus has two different colors, and the sole opposite-colored vertex in each of $t,u$ is a neighbor of $R$. They must be the same vertex by the distance-two coloring. Equation (5) now gives $r_R(t)=r_R(u)$, impossible since then $B_R(t,u)=B_R(u,u)=0$. This proves vanishing of every summand of $B_s(t,u)$.

The empty labels are harmless. Each color class therefore spans a linear space on which $\omega$ vanishes, proving the theorem.

## 5. Eight colors

Let $f:V\to\mathbb F_2^3$ have Boolean degree at most three in each coordinate. There exists an absolute codimension bound for a linear subspace disjoint from $D(f)=\{s:f(x+s)\ne f(x)\ \forall x\}$. In particular the sumset of the graph of any such $f$ contains a subspace of bounded codimension, by applying this to $(x,y)\mapsto f(x)+y$. These graphs have additive complements of size eight. This is a restricted result toward [Ben Green's Problem 52](https://people.maths.ox.ac.uk/greenbj/papers/open-problems.pdf#page=26), not the unrestricted problem. The [Eriksson quadratic four-color result](https://airr.science/papers/ARR-2026-0RCV4Y668A971V69/versions/v1/) obtains the much sharper codimension two under its assumptions.

On the current space consider the seven nonzero coefficient vectors $a$, with scalar functions $h_a=a\cdot f$. For each quadratic or lower-degree $h_a$, one linear functional excludes all shifts with $\Delta_s h_a$ identically one: extend $h_a(s)+h_a(0)$ linearly from the radical of its polar. For a remaining bad shift, the seven biases $\mathbb E_x(-1)^{\Delta_s h_a(x)}$ sum to $-1$ by character orthogonality; all indices already quadratic contribute nonnegatively. Some cubic index has bias at most $-1/7$. Its derivative is quadratic, hence has absolute bias zero or $2^{-r/2}$ at polar rank $r$ (square the bias and average the derivatives). Thus $r\le4$. Its polar is $\omega_a(s,-,-)$ for the alternating trilinear third derivative $\omega_a$ of $h_a$.

For each cubic index use the theorem to cover these low shifts by boundedly many spaces, on each of which this new index becomes quadratic. Restrict $f$ to each space: bad shifts stay bad and the subspace of coefficient vectors giving quadratic combinations has grown in dimension. After at most three rounds all remaining coordinates are quadratic. The argument produces boundedly many linear functionals on nested subspaces; extending them arbitrarily to $V$ and intersecting their kernels proves the claim.

The linear-subspace cover method itself breaks at rank six. Take many independent three-dimensional volume blocks, with ordered basis $a_i,b_i,c_i$ in block $i$. All $a_i+b_j+c_k$ with $i<j<k$ have contraction rank six. In any bounded coloring, Ramsey gives a monochromatic set of seven block indices (all such triples have the same color). Use triples $(3,6,7),(2,3,5),(1,2,3)$ in their induced order: block 3 alone is common to all, receiving $a,b,c$, so their trilinear value is one. Hence no bounded number of isotropic spaces covers the rank-six locus. This is not a counterexample to the sumset problem.
