# Prime linear forms in orbit algebras

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../review/reports/r435.md). This is not peer review or formal verification.

Proposed proof, not externally verified.

## 1. Statement and attribution

Let $G$ be a permutation group on an infinite set $E$ and let $K$ be a field of characteristic zero. Write $V_j(E)$ for **all** functions from the $j$-element subsets of $E$ to $K$. Write $V(E)=\bigoplus_{j\ge0}V_j(E)$, with product
$$
(fg)(S)=\sum_{A\subseteq S,\ |A|=m} f(A)g(S\setminus A)
\qquad(f\in V_m,\ g\in V_n,\ |S|=m+n).
$$
The orbit algebra is $A=V(E)^G$. We use finite sums of homogeneous components, with **no** support condition within a homogeneous component. Let $e\in A_1$ be identically one.

**Theorem.** If $G$ has no finite point orbit, then for every nonzero $L\in A_1$, multiplication by $L$ is injective and $A/LA$ is an integral domain. In particular,
$$
A/eA\text{ is an integral domain}\quad\Longleftrightarrow\quad
G\text{ has no finite point orbit}.
$$
There is no countability, transitivity, closedness or oligomorphicity hypothesis.

This is the strongly entire assertion of [Cameron's Problem 2](https://webspace.maths.qmul.ac.uk/p.j.cameron/pgprob.html) for $K=\mathbb C$, with the nonconstant linear forms included as well. See Cameron, [*The algebra of an age*](https://www.cambridge.org/core/books/abs/model-theory-of-groups-and-automorphism-groups/algebra-of-an-age/39EE665D747C7B6176562ECADC879330) (1997), and [Gilbey, *Permutation Group Algebras*](https://arxiv.org/pdf/math/0112173#page=1), Conjecture 1.1 and Theorem 3.1 (non-zero-divisors in degree one). The distinction between the algebra and the quotient is essential: **entirety of the algebra itself is already Pouzet's theorem**, even in the more general setting of ages with empty kernel. See [Pouzet, RAIRO 42 (2008), 83–103](https://www.numdam.org/item/ITA_2008__42_1_83_0.pdf), Conjectures 1.1 and Theorems 1.2–1.3 ([preprint](https://arxiv.org/pdf/0704.1548), numbering 0.1–0.3).

We use Pouzet's general product theorem on **another ground set**. Alternating transversal tests both recognize divisibility by $L$ and multiply there. It matters that the tests for the two factors can be put on a single ground set without cancellation.

## 2. An elementary incidence lemma

For an infinite set $X$ and $k\ge1$, take $k$ ordered pairs $(a_i,b_i)$ with all $2k$ entries distinct. Put $x_{i,0}=a_i,\ x_{i,1}=b_i$ and test $u\in V_k(X)$ by
$$
\sum_{\delta\in\{0,1\}^k}(-1)^{\sum_i\delta_i}
u(\{x_{i,\delta_i}:1\le i\le k\}).
\tag{1}
$$

**Lemma.** All tests (1) vanish if and only if $u=e_X h$ for a unique $h\in V_{k-1}(X)$, where $e_X$ is the singleton constant. For $k=0$ the sole test means evaluation at the empty set and the image from negative degree means zero.

**Proof.** First work on a finite set of size $N$. The usual inclusion map $h\mapsto e_X h$ in degree $r$ is injective if $N\ge 2r+1$. Indeed this is immediate for $r=0$. If $e_Xh=0$, subtract its values on $T\cup\{x\}$ and $T\cup\{y\}$ for $r$-sets $T$ outside distinct $x,y$. This gives zero after multiplying the degree-$(r-1)$ function
$$
U\longmapsto h(U\cup\{x\})-h(U\cup\{y\})
$$
by the singleton constant on the complement of $\{x,y\}$. Induction applies. Thus every single exchange preserves $h$, making it constant; $(r+1)h=0$ gives the assertion.

Now let $N\ge2k$. The image from degree $k-1$ is annihilated by (1): each summand after a deletion cancels on switching the missing pair. Its dimension is $\binom N{k-1}$. Number the points $1,\ldots,N$. For each set $B=\{b_1<\cdots<b_k\}$ with $b_i\ge2i$, successively choose distinct $a_i<b_i$ outside $B$ (at least $i$ candidates before previous choices). The corresponding test has its unique term of largest sum of point numbers at $B$, with coefficient $(-1)^k$. The tests are therefore independent by triangularity, breaking ties arbitrarily.

There are $\binom Nk-\binom N{k-1}$ such $B$. In a bad set, exchange selected and unselected positions in the prefix ending at the first excess of selected over unselected. This gives an arbitrary $(k-1)$-set, with inverse reflection up to the first excess of unselected, which exists since $N\ge2k$. The dimension bound now gives the claimed equality of image and common kernel.

For infinite $X$ restrict to each finite set of size at least $2k$. The unique quotients agree under restriction between such sets, hence on all common arguments by passing to the finite union. This defines the global quotient and proves uniqueness. $\square$

## 3. Multiplicative tests modulo a linear form

Temporarily let $L\in V_1(E)$ have infinite support $X$, and put $Z=E\setminus X$. Write $L(x)$ for the singleton value. Allow two sorts of **atoms**:
* an ordered pair $(a,b)$ of distinct points of $X$, with respective weights $1/L(a),-1/L(b)$;
* a singleton $z$ of $Z$, with weight $1$.

For any family $W$ of atoms with mutually disjoint underlying vertex sets, form a map $D_W:V(E)\to V(W)$ by
$$
(D_W f)(B)=\sum_{(x_w)_{w\in B}}\left(\prod_{w\in B} c_w(x_w)\right)
 f(\{x_w:w\in B\}),\qquad |B|=\deg f.
\tag{2}
$$
Here $x_w$ runs over the vertices of $w$, with the weights $c_w$ just specified. Extend linearly. This is a unital graded algebra map: a splitting of the chosen vertices in the product corresponds bijectively to a splitting of $B$, after which the choices and weights factor. Also $D_W L=0$ on both kinds of atoms.

We claim
$$
\bigcap_W\ker D_W = L V(E), \qquad
L:V_j(E)\to V_{j+1}(E)\ \text{injective for every }j.
\tag{3}
$$
For the reverse inclusion in the kernel identity take a homogeneous $f$ of degree $k$ killed by all tests. Fix a subset $T$ of $Z$ of size at most $k$. On $X$ form the slice
$$
u_T(S)=\frac{f(S\cup T)}{\prod_{x\in S}L(x)},\qquad |S|=k-|T|.
$$
Using singleton atoms for $T$, (2) gives every test (1) of this slice, including degree zero. Thus $u_T=0$ when $|T|=k$; otherwise $u_T=e_X h_T$ uniquely. For $k\ge1$ set
$$
h(U\cup T)=h_T(U)\prod_{x\in U}L(x),\qquad U\subseteq X,\ T\subseteq Z,\ |U|+|T|=k-1.
$$
Then $f=Lh$, since only deletions of points in $X$ contribute. Conversely any quotient has to give those same slice quotients, proving uniqueness and injectivity. In degree zero the common kernel is zero. This proves (3).

Return to $G$ with no finite point orbit. Every nonzero invariant $L$ has infinite support. Crucially,
$$
LV(E)\cap A=LA:
$$
if $f=Lh$ is invariant, each translate of $h$ is a quotient of the same $f$ by the same $L$, so equals $h$. This uses neither averaging nor a finite-support assertion. It is a group-invariance argument, not an assertion about invariance under partial isomorphisms in an arbitrary age.

## 4. A simultaneous test and primeness

We recall the finite avoidance lemma. When all point orbits are infinite, any finite set $F$ has a translate missing any prescribed finite set $P$. For completeness induct on $|F|$. If $F\ne\varnothing$ it has infinitely many distinct translates, since their union is infinite. Among them there is an infinite subfamily with constant pairwise intersection $J$: either choose disjoint members greedily, or some point is in infinitely many members and one removes it, applies the same argument at smaller size and restores it. We have $|J|<|F|$. First translate this whole family so the common intersection misses $P$, by induction on the avoidance statement. Its remaining parts are disjoint, so one translated member misses $P$.

Take homogeneous $f,g\in A$ of positive degrees $m,n$, neither in $LA$. For each, (3) supplies a finite family of atoms witnessing a nonzero value of (2). By avoidance, alternately translate the two witness families to obtain countably many copies of each with **all** vertex supports disjoint from one another. Keep the order within each pair. Since $L,f,g$ are invariant, every translated test retains its nonzero value. Let $W$ consist of all these atoms.

Now $D_W f,D_W g$ are nonzero functions on $[W]^m,[W]^n$ respectively. Their supports each contain infinitely many disjoint members, so their union has no finite transversal. By [Pouzet's Theorem 1.3](https://www.numdam.org/item/ITA_2008__42_1_83_0.pdf#page=4) (Theorem 0.3 in the preprint), their product is nonzero. That theorem applies to arbitrary maps, without any group hypothesis on $W$. Thus
$$
D_W(fg)=(D_W f)(D_W g)\ne0,
$$
so $fg\notin LA$. Constants present no issue. The quotient is graded; taking the lowest nonzero homogeneous component of each factor proves it has no zero-divisors. Its degree zero is $K$, so the ideal is prime.

Conversely if $C$ is a finite point orbit, its singleton indicator in $A_1$ is not proportional to $e$, since $E$ is infinite. Its class modulo $eA$ is nonzero but its power $|C|+1$ vanishes. This proves the equivalence, and also settles the intransitive direct-product question in Cameron's Problem 2, since the point orbits there are exactly the point orbits of the two factors. $\square$

## 5. An optional direct check of the product step

Here is the needed infinite special case of Pouzet's Ramsey–shuffle argument, included to make the proof independent of any quantitative bound. On $W$ group the successive pairs of witness copies into blocks of $m+n$ atoms, with slots numbered consistently. Put $u=D_W f,\ v=D_W g$. Only countably many coefficients occur. Their generated subfield embeds into $\mathbb C$: send a countable transcendence basis to algebraically independent complex numbers and extend over the algebraic part.

Encode a finite atom subset by the word of its nonempty slot subsets in increasing block order, omitting empty blocks. For each possible word of weight (total slot count) $m$ or $n$, use infinite Ramsey on the choices of its increasing block indices, colouring the appropriate coefficient by zero or one of eight half-open angular sectors of width $\pi/4$. Do this for both functions as applicable. There are only finitely many words, so thin to an infinite block sequence where all these colours are fixed word by word. The two one-block witnesses survive.

Of the nonzero words for $u$, take one of greatest length $p$, and similarly length $q$ for $v$. Fix any alphabet order and take the lexicographically largest shuffle among all pairs of nonzero words of these lengths, preserving internal order. Evaluate $uv$ on a realization of this shuffle in $p+q$ blocks. Every nonzero summand must allocate each occupied block wholly to one factor: splitting any block would make the two occupied lengths sum to more than $p+q$. Therefore each summand is a shuffle splitting. Moreover its two words must each be the lexicographically largest supported word of its respective length. Otherwise replacing the smaller word in just its allocated positions would give a strictly larger available shuffle. Thus all nonzero products have arguments in one common sector of width at most $\pi/2$ modulo $2\pi$. At least one is nonzero by construction, so their sum cannot vanish.

## 6. A numerical consequence

Suppose $G$ is oligomorphic with no finite point orbits, and let $a_j$ be the number of orbits on unordered $j$-subsets, $a_{-1}=0$. Over $\mathbb C$ the first differences $d_j=a_j-a_{j-1}$ are the dimensions of the pieces of $A/eA$ by injectivity. When $d_r,d_s>0$ we get
$$
d_{r+s}\ge d_r+d_s-1.
$$
Indeed the multiplication map on the tensor product has kernel missing every nonzero decomposable tensor. Projectively the Segre variety of dimension $d_r+d_s-2$ cannot avoid a linear subspace of codimension at most its dimension, by the projective dimension theorem. This proves the bound (also immediate for zero kernel). In particular the degrees of strict growth are closed under addition. This is a consequence of primeness; it does not assert strict growth at every degree.
