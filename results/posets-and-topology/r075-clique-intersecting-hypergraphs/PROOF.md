# Clique intersections in uniform hypergraphs

**Research draft.** [Yijia Fang and Hao Huang, *Extremal $K_t$-intersecting graph families for large $t$*, v1, Question 7.2, p. 22](https://arxiv.org/pdf/2611.27793v1#page=22) ask for the clique intersection bound for each fixed uniformity $k$ and all sufficiently large $t$. We propose the bound with a threshold independent of $k$, including the two-family version and uniqueness.

**Theorem.** For all sufficiently large $t$, all $2\le k<t$ and all $n\ge t$, put
$$
E=\binom{[n]}k,\qquad m=\binom tk,\qquad C_U=\binom Uk\quad (U\in\binom{[n]}t).
$$
Suppose $\mathcal A,\mathcal B\subseteq 2^E$ and every $A\in\mathcal A$, $B\in\mathcal B$ have $C_U\subseteq A\cap B$ for some $U$. Then
$$
|\mathcal A|\,|\mathcal B|\le 2^{2(|E|-m)}.
$$
Equality holds precisely when both families consist of all supersets of the same $C_U$. In particular the maximum for one family is $2^{|E|-m}$.

The spectral reduction and interpolation framework come from Fang and Huang, Sections 2–5. Their Theorem 2.1 supplies the spectral certificate for $k=2$. This draft supplies the hypergraph case. The finite construction for $3\le k\le t-2$ uses just the first two terms of inclusion-exclusion to estimate a projection. At $k=t-1$ that estimate fails. We construct a measure with prescribed local marginals in [a separate lemma](linear.md). For both cases a recursion on identifications of vertices controls the probability of an empty quotient, which for hypergraphs can be large even with arbitrarily many vertices.

## 1. Spectral reduction

Write $v(S)=|\bigcup_{e\in S}e|$ for $S\subseteq E$, and call each $C_U$ a block. Use the Walsh characters $\chi_S(x)=(-1)^{|S\cap x|}$, with Fourier coefficients defined by uniform averaging. We seek a real function $g$ on $2^E$ with
$$
\widehat g(D)=0\quad\text{if }D\cap C_U=\varnothing\text{ for some }U,
\qquad
g(S)=
\begin{cases}
2^m-1&S=\varnothing,\\
-1&0<v(S)\le t,
\end{cases}
\quad |g(S)|<1\quad(v(S)>t).
\tag{1}
$$
Equivalently $f=\chi_E g$ has Fourier support on hypergraphs containing no block, since multiplication by $\chi_E$ complements frequencies. For $k=2$ the proof in Fang and Huang (Theorem 3.1 and Lemmas 5.1–5.3) gives exactly these properties for $f$, with the values converted by the sign $\chi_E$.

Let $a,b$ denote the indicators with densities $\alpha,\beta$. Since $A\triangle B$ misses a block, Fourier inversion gives
$$
0=2^{-|E|}\sum_{A\in\mathcal A,B\in\mathcal B}\widehat g(A\triangle B)
 =\sum_S g(S)\widehat a(S)\widehat b(S).
$$
Parseval and Cauchy–Schwarz yield
$$
(2^m-1)\alpha\beta\le
\sqrt{\alpha\beta(1-\alpha)(1-\beta)}
\le\sqrt{\alpha\beta}(1-\sqrt{\alpha\beta}).
$$
This proves the bound. Equality forces $\alpha=\beta=2^{-m}$, with the absolute values of the two nonconstant Fourier vectors identical by equality in Cauchy–Schwarz. Both vanish for $v(S)>t$ by strictness in (1).

For an inclusion-minimal $M\in\mathcal A$, setting all variables outside $M$ to zero in the multilinear polynomial for $a$ gives $\prod_{e\in M} x_e$. Thus some Walsh term with nonzero coefficient contains $M$ in its index, so $v(M)\le t$. As $M$ contains a block by the cross condition, $M$ itself is that block. Every member of $\mathcal B$ contains $M$, hence $\mathcal B$ is the entire family of supersets by its density. In particular $M\in\mathcal B$, forcing the same conclusion for $\mathcal A$. The converse is immediate.

## 2. A finite construction

Take $N=m^8$ in place of $n$. We construct (1) with
$$
\max_{v(S)>t}|g_N(S)|\le m^{-10}.
\tag{2}
$$
We can average over permutations of $[N]$ to ensure invariance. For $k=t-1$, any two blocks share at most one coordinate, each coordinate belongs to at most $N$ blocks, and $m=t$. Thus [the linear case](linear.md) gives (2) and (1).

Suppose now $3\le k\le t-2$. Write $M_0=\binom Nt$ and $d=\binom{t-1}{k-1}$. Any two distinct blocks meet in at most $m-d$ coordinates. Uniformly in this range
$$
d\gg t\log m\quad\text{in the sense that}\quad
\frac{d}{t\log m}\longrightarrow\infty.
$$
Indeed at the two endpoints $d=\binom{t-1}2$ and $m\le t^3$. In the interior $d\ge\binom{t-1}3$ while $\log m\le t\log 2$. In particular $M_0^3 2^{-d}=o(m^{-A})$ for each fixed $A$.

Let $P$ be the orthogonal projection retaining precisely the frequencies $D$ which miss at least one block. Let $P_C$ retain those missing block $C$. Its matrix in the point basis has entries $2^{-m}\mathbf 1_{S\triangle T\subseteq C}$, by averaging over the coordinates of $C$. The matrix of $R=P-\sum_C P_C$ has every entry bounded in magnitude by
$$
\mathbb E\binom{Z}{2}\le M_0^2 2^{-m-d},
$$
where $Z$ is the number of blocks missed by a uniform $D$. Indeed the multiplier has magnitude $Z-\mathbf 1_{Z>0}$, and the union of two distinct blocks has size at least $m+d$.

Write $B_0=\{S:v(S)\le t\}$, the union of the subcubes $2^C$, and let $J$ be pointwise restriction to $B_0$ with zero elsewhere. For any $u=Ju$ with $\sum_{T\subseteq C}u(T)=0$ for every block, let $h=\max_{T\ne\varnothing}|u(T)|$. Then $|u(\varnothing)|\le 2^m h$ and $\sum_T|u(T)|\le (M_0+1)2^m h$. Also $P_Cu(S)=0$ when $S\subseteq C$. Otherwise $S\triangle T\subseteq C$ forces $T$ nonempty with its part outside $C$ fixed, and $T$ lies inside some other block $C'$ if $u(T)\ne 0$. There are at most $2^{m-d}$ choices for $T$ for each $C'$. Thus
$$
\|Pu\|_\infty\le (M_0^2+(M_0+1)M_0^2)2^{-d} h=:\eta h.
$$
The map $JP$ preserves the above zero sums because $\mathbf 1_{2^C}$ is fixed by both self-adjoint operators.

Start with $u_0$ supported on $B_0$ with the prescribed values in (1) and set $u_{j+1}=JPu_j$. The zero sums hold initially and persist. Thus $y=\sum_{j\ge0}Pu_j$ converges with $\|y\|_\infty\le\eta/(1-\eta)$. Put
$$
g_N=u_0-(I-J)y.
$$
Its prescribed values persist, and $Pg_N=Pu_0-y+\sum_{j\ge0}Pu_{j+1}=0$. This gives (2).

## 3. Empty quotients

For $S\subseteq E$, color the vertices independently and uniformly from $[q]$. Form $Q(S)$ by retaining every edge with $k$ distinct colors, replacing it by its color set and ignoring multiplicities. For every nonempty $S$,
$$
\Pr(Q(S)=\varnothing)=\sum_{j\ge1} c_j q^{-j},
\qquad |c_j|\le (2k^2)^j.
\tag{3}
$$
This is a finite polynomial, with the bound independent of $n$ and $|S|$.

To prove this choose an edge, order its vertices $1,\ldots,k$ locally, and write $I_{ab}$ for equality of their colors. The indicator that this edge survives is
$$
\prod_{b=2}^k\left(1-\sum_{a<b}I_{ab}\right).
$$
Indeed the earliest repeated color makes a factor zero. Expand one minus this product to impose the failure of this edge. Each term chooses a nonempty forest of $r$ pairs, since each vertex points to at most one earlier vertex. There are at most $(k^2)^r$ terms of rank $r$. Its equalities have probability $q^{-r}$, and conditional on them the contracted vertices have independent uniform colors. Discard edges with repeated vertices and apply the same rule to the remaining hypergraph. The recursion ends since every step reduces the vertex count. Paths contributing to degree $j$ have successive ranks forming a composition of $j$, hence there are at most $2^{j-1}(k^2)^j$ such paths, counted with multiplicities. This proves (3).

## 4. Transfer to arbitrary vertex sets

Use [Fang–Huang, Lemma 4.1](https://arxiv.org/pdf/2611.27793v1#page=14) with $L=m$, so $q_i=\lfloor m^8/i^2\rfloor\in[m^6,m^8]$ for $1\le i\le m$. Their interpolation weights satisfy
$$
\sum_i\beta_i=1,\qquad \sum_i\beta_i q_i^{-r}=0\ (1\le r<m),\qquad
\sum_i|\beta_i|\le 4m.
$$
Let $f_N=\chi_{\binom{[N]}k}g_N$, and set
$$
f(S)=\sum_i\beta_i\mathbb E_{q_i} f_N(Q(S)),
$$
padding unused vertices as isolates. For any fixed coloring, a Walsh character indexed by a block-free $H$ on $[N]$ pulls back to a function depending only on edges with $k$ distinct colors and color set in $H$. These edges cannot contain a block, as every pair of vertices in a block shares an edge, forcing all $t$ colors distinct and giving a block in $H$. The pulled-back function therefore has Fourier support only on block-free sets. This proves the required Fourier property of $f$.

For $1\le v(S)\le t$ the expectation is a polynomial in $1/q$ of degree at most $v(S)-1$. Indeed each partition of the incident vertices into $b$ nonempty color classes has probability $(q)_b/q^{v(S)}$, with falling factorial notation. The value given that partition is independent of the labels by symmetry. Only the discrete partition contributes to the constant term, giving $(-1)^{|S|+1}$. Since $t\le m$, interpolation gives this value exactly. At $S=\varnothing$ we get $2^m-1$.

For $v(S)>t$ first bound the contribution of empty quotients using (3). All degrees below $m$ cancel and $k\le m$, so the absolute contribution is at most
$$
4m\,2^m\sum_{j\ge m}(2m^{-4})^j=o(1).
$$
Next choose edges of $S$ until the number of incident vertices first exceeds $t$, so at most $t+k$ are used. If their colors are distinct then $v(Q(S))>t$. Hence the contribution from nonempty quotients on at most $t$ incident vertices has absolute value at most $4m\binom{t+k}2 m^{-6}=o(1)$. The rest contributes at most $4m\cdot m^{-10}$ by (2). Thus $g=\chi_E f$ satisfies (1), proving the theorem.

## Scope and provenance

[Ge, Conjecture 1.3](https://math.mit.edu/documents/spur/2022Ge.pdf#page=1) also asks for stability. We address size and equality in the stated range and leave stability open. For triple systems see [Mani and Zhang, Question 1.6](https://math.mit.edu/research/highschool/primes/materials/2024/Mani-Zhang.pdf#page=3) and [Badalov](https://doi.org/10.6084/m9.figshare.35188636) for finite five-clique cases. The [pattern supplement](../../../self-posed/r128-typical-hypergraph-targets/PROOF.md) treats non-complete targets and agreement on a block.


The fixed-$k$ question already follows from the interior case and the cited graph theorem. The endpoint lemma makes the threshold uniform. This argument leaves small $t$ open except for previously known cases. Fang and Huang cite Mani and Zhang for the tetrahedron. A bounded arXiv search on clique-, tetrahedron- and $K_t$-intersecting families, and a check of the local catalogs, turned up no other answer to Question 7.2. This is a proposed proof, with no external review or claim of established priority.

**Finite check.** Running [check.py](check.py) with Python 3 compares the recursion in (3) against direct enumeration of all color partitions, as exact polynomials. The two computations agreed for all 34,845 nonempty hypergraphs with $(n,k)$ among $(5,2),(5,3),(5,4),(5,5),(6,4)$. This checks the quotient identity on these instances only.
