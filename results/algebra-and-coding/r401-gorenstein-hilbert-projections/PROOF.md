# Exact two-entry projections and least tails of Gorenstein Hilbert vectors

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r401.md). This is not peer review or formal verification.

Research draft, pending independent review. This proof is standalone. Work over a field of characteristic zero or characteristic strictly greater than the socle degree.

## 1. The theorem

Let $h_r=\dim A_r$ for a standard graded Artinian Gorenstein algebra with socle degree $d$. Fix
$$
             1\le i< j\le\lfloor d/2\rfloor,\qquad h_i=n\ge1.
$$
We do **not** fix any other entry. In particular if $i>1$ the codimension is allowed to vary.

Write $D=d-i$. Take degree-$D$ monomials in the ordered variables $y,u_1,u_2,\ldots$ in **colex** order: the smaller exponent at the largest index where they differ comes first; $y$ has the lowest index. Let $b_l(M)$ be the number of distinct degree-$l$ divisors of the first $M$ monomials, with $b_l(0)=0$. Thus $b_D(M)=M$.

Let $F_l(s)$ be the Macaulay bound for growth from $s$ at degree $l$ to degree $l+1$: in the greedy $l$-binomial expansion replace each $\binom a b$ by $\binom{a+1}{b+1}$. Set $F_l(0)=0$ and denote iteration from degree $i$ up to $j$ by $F_{i\to j}$.

**Theorem.** The possible values of $h_j$ are exactly all integers in
$$
 \boxed{\displaystyle
  \left[\ \min_{M\ge0:\ M+b_i(M)\le n}
      \{b_j(M)+b_{d-j}(M)+n-M-b_i(M)\},\quad F_{i\to j}(n)\ \right].}
 \tag{1}
$$
Moreover for fixed $i,d,n$ there is a **single** algebra attaining all lower endpoints for $i<j\le\lfloor d/2\rfloor$, and a single one attaining all upper endpoints. A common minimizing $M$ is given in §6.

For $i=1$ this determines the least entire Hilbert vector in every codimension and socle degree, in the componentwise order. By symmetry it classifies all vectors in socle degrees four and five. For larger socle degrees we do not assert that arbitrary choices of intermediate entries satisfying every pairwise constraint can be realized simultaneously.

### Relation to earlier results

[Migliore, Nagel and Zanello](https://arxiv.org/pdf/math/0609414) proved Stanley's conjecture on the **asymptotic** minimum in socle degree four. Their [later paper, Theorem 2.4 and Theorem 3.6](https://arxiv.org/pdf/0801.1569) gives an adjacent-entry lower bound and sharp asymptotics in every fixed socle degree. In their example on pp. 2–3, (1) makes $(1,125,95,77,71,77,95,125,1)$ the least vector: the stated lower estimate $70$ at the middle is not attained. See §7 here for an exact comparison to their Proposition 2.6.

[Migliore and Zanello, pp. 1–2](https://academicweb.nd.edu/~jmiglior/MZ3-unimodal.pdf) discuss the exact problem, credit Zanello for the interval in degree four and classify all vectors in socle degrees four and five through codimensions $17$ and $25$ respectively in arbitrary characteristic. Their first nonunimodal examples $(1,13,12,13,1)$ and $(1,17,16,16,17,1)$ are recovered at $M=10,14$. The former is Stanley's construction. [Bezerra, Gondim, Ilardi and Zappalà, §3](https://arxiv.org/pdf/2206.05572v3#page=6) give further exact values and bounds. For instance in degree four after their exact range through $n=20$, (1) gives $n-\min h_2=2,2,3$ at $n=21,22,23$ respectively, compared to inequalities in Proposition 3.8.

On the full Perazzo subsequence see [Gondim, Ilardi and Zappalà, original Conjecture 2.7](https://arxiv.org/pdf/2206.05572v1#page=5), the [revised Conjecture 2.6](https://arxiv.org/pdf/2206.05572v3#page=6) and [Capasso, Theorem 5.9](https://arxiv.org/pdf/2502.13276v3#page=21) for a claim of minimality on that subsequence. We do not use the last paper's support reduction. The upper growth operation and the trivial-extension construction are classical. Our assertion is the exact projection (1) and simultaneous extremality, not a new claim to those prior special results. The interval in (1) does not vary one pair while fixing **all** other entries, as in the Gorenstein Interval Conjecture.

The key step is to follow kernels along a **single pencil**. All their Taylor coefficients form a totally isotropic subspace for one auxiliary symmetric pairing, which supplies both copies of the low-degree shadow counts in the threshold.

## 2. Colex and a contraction lemma

The lower shadows of a colex prefix are themselves prefixes; numerically,
$$
               b_l(M)=\min\{s:F_l(s)\ge b_{l+1}(M)\}\quad (1\le l<D).
 \tag{2}
$$
Indeed the largest degree-$l$ divisor of a degree-$(l+1)$ monomial is obtained by deleting its smallest-index factor. Grouping by this divisor gives consecutive blocks in the order of those divisors, with size equal to the smallest index in the divisor (number variables from one). The first $s$ blocks have total size $F_l(s)$. For $l=1$ this is $\binom{s+1}2$. For $l>1$ write $s=N_l(a)+e$, where $N_l(a)=\binom{a+l-1}l$ and $0\le e<N_{l-1}(a+1)$. The complete part contributes $N_{l+1}(a)$; the remaining $e$ divisors are the next variable times the first $e$ in degree $l-1$, contributing $F_{l-1}(e)$. This is the binomial recursion. We use Macaulay's theorem that adjacent Hilbert entries of a standard graded algebra satisfy the growth bound $F_l$.

The following elementary substitute for a generic-initial-space argument will be useful. For a space $R$ of symmetric $m$-linear forms on a vector space $V$, write $R X^a$ for contraction with $a$ copies of $X\in V$. Assume $m\le d$, $R\ne0$, and extend to an algebraic closure when taking general points.

**Lemma.** For a general $X$, the numbers
$$
                       x_l=\dim R X^{m-l},\quad 0\le l\le m,
$$
satisfy $x_0=1$ and $x_{l+1}\le F_l(x_l)$ for $1\le l<m$.

In fact put $T_l=R X^{m-l}$, $T_{-1}=0$, and $K_l=\ker(X:T_l\to T_{l-1})$. Then $\dim K_l=x_l-x_{l-1}$, with $x_{-1}=0$, because the maps are surjective. We claim that contracting $K_{l+1}$ by any $Y$ lands in $K_l$. Write its element as $X^{m-l-1}g(X)$ with $g(X)\in R$ and $X^{m-l}g(X)=0$. We may take $g$ locally rational in $X$ by constant-rank elimination, through any prescribed kernel value. Differentiate the last identity in direction $Y$:
$$
           (m-l)Y X^{m-l-1}g(X)=-X^{m-l}\partial_Y g(X)\in T_l .
$$
The left side is killed by $X$ as well. This proves the claim.

Thus the spaces $K_l$ form an inverse system: their orthogonals in the corresponding degrees of $\operatorname{Sym} V$ form an ideal, taking $K_l=0$ for $l>m$. Its quotient has Hilbert entries $\dim K_l$, with $x_0=1$ by polarization. Adjoining a free variable gives the cumulative entries $x_l$, proving the lemma by Macaulay.

## 3. From a drop to a numerical certificate

For necessity extend scalars to the algebraic closure. Identify $A_d$ with the field. By the perfect pairing an element of $A_l$ is a symmetric $(d-l)$-linear form on $V=A_1$, with multiplication by $X\in V$ acting by contraction. Products of subspaces denote spans. Set
$$
               t=j-i,\qquad m=d-j+1,\qquad h=d-2i ,
$$
so $h\ge2t$, $m\ge j+1$, $D=m+t-1$.

Suppose $\delta=n-h_j>0$. We shall obtain nonnegative integers $x_0,\ldots,x_D$ with $x_0=1$, $x_{l+1}\le F_l(x_l)$ for $1\le l<D$, and
$$
 \begin{aligned}
 G(x)&:=\sum_{l=m}^D x_l-\sum_{l=i+1}^{j}x_l\ \ge\ \delta,\\
 C(x)&:=\sum_{l=0}^D x_l+\sum_{l=0}^i x_l\ \le\ n.
 \end{aligned}
 \tag{3}
$$

For general $P\in V$ put
$$
       U_a=\ker(P^a:A_i\to A_{i+a}),\quad
       R_a=P^{a-1}U_a\subset A_{i+a-1}\quad (1\le a\le h),\quad U_0=0 .
$$
Thus $\dim R_a=\dim U_a-\dim U_{a-1}$. Local rational sections through arbitrary kernel values exist on the open set of constant ranks. Differentiating $P^a u(P)=0$ in direction $X$ gives $P^a\partial_X u=-a X P^{a-1}u$, whence $\partial_X u\in U_{a+1}$ and
$$
                            R_a V\subset R_{a+1}\quad(a<h).
 \tag{4}
$$

Set $R=R_t$, a space of $m$-linear forms, and $c_l=\dim R A_{m-l}$ for $0\le l\le m$. Put $q=\dim U_t$. The spaces $P^t A_i$ and $K=U_t A_{D-j}$ are orthogonal in degrees $j,d-j$. Consequently $h_j\ge n-q+\dim K$ and $q>0$. By (4) and perfect pairing this implies $R\ne0$.

Choose general $X\in V$. Define
$$
 x_l=\begin{cases}
       \dim R X^{m-l} & 0\le l\le m,\\
       \dim R_{d-i+1-l} & m\le l\le D .
      \end{cases}
 \tag{5}
$$
The definitions agree at $m$, and $\sum_{l=m}^D x_l=q$. These counts have the required Macaulay growth: for the lower part use §2, and for the upper part use (4), since contraction of the space in each degree lands in the preceding one. Equivalently take the inverse system $R_1,\ldots,R_t$ in descending degrees and all contractions of $R_t$ below.

For $0\le b<t$ take the nested subspaces $P^b U_t A_{D-j-b}\subset K$ (the subscripts are nonnegative since $D-j=h-t\ge t$). Multiplication by $P^{t-1-b}$ kills the next subspace and gives $R A_{D-j-b}$ of dimension $c_{i+1+b}$. Hence
$$
       \dim K\ge\sum_{l=i+1}^j c_l\ge\sum_{l=i+1}^j x_l.
$$
This gives $G(x)\ge\delta$.

## 4. The pencil and its isotropic span

Consider the symmetric pairing on $A_i$ given by $(u,v)\mapsto P^h u v$, whose associated map $B=P^h:A_i\to A_{d-i}$ has kernel $U_h$. By (4),
$$
       \dim U_h=\sum_{a=1}^h\dim R_a
          \ \ge\ q+\sum_{l=i+1}^{m-1}c_l
          \ \ge\ \sum_{l=i+1}^D x_l .
 \tag{6}
$$
Here for $a>t$ we used $R_a\supset R_t A_{a-t}$, and $m-(h-t)=i+1$.

Follow the subspace $U_t$ along $P+zX$ with the **same** $X$ as in (5). For any two rational kernel sections $u(P+zX)$ and $v(P+sX)$ regular about zero, we have the identity in two independent parameters
$$
                         P^h u(P+zX)v(P+sX)=0 .
 \tag{7}
$$
Indeed express $(s-z)P=s(P+zX)-z(P+sX)$ and expand the $h$-th power. Each term contains $t$ copies of one of these linear forms since $h\ge2t$. It kills the corresponding section. Cancel $(s-z)^h$.

Let $L\subset A_i$ be the span of all Taylor coefficients at zero of all these sections. Comparing coefficients in (7), $L$ is totally isotropic. The pairing modulo its radical is nondegenerate, so
$$
                         \operatorname{rank} B\ \ge\ 2\dim B L .
 \tag{8}
$$
To count the right side, let $u_b$ denote the coefficient of $z^b$ in $u(P+zX)$. For $0\le b\le m$ one has
$$
      P^{t-1+b}u_b=(-1)^b\binom{t-1+b}b X^b P^{t-1}u_0,
                 \qquad P^{t+b}u_b=0 .
 \tag{9}
$$
In fact expand $P=(P+zX)-zX$ in $P^{t-1+b}u(P+zX)$. Any term with $t$ copies of $P+zX$ vanishes, so at least $b$ factors $zX$ are required, giving exactly the displayed coefficient. With one more power of $P$ at least $b+1$ are needed.

Now take $b=h-t+1+k=m-i+k$ for $k=0,\ldots,i$ in succession. Multiply $B u_b$ by $P^k$. By (9) all earlier orders are killed, and the current images span $R X^{m-i+k}$, of dimension $x_{i-k}$. The coefficients in (9) are nonzero, and every $u_0\in U_t$ is available. It follows that
$$
              \dim B L\ge \sum_{l=0}^i x_l .
$$
Combining (6) and (8) with $n=\dim U_h+\operatorname{rank}B$ proves the cost bound of (3).

## 5. Compressing a certificate and attaining the lower bound

Call the number of non-$y$ factors in a monomial its weight. Given (3), take the prefix ending with the $q$-th monomial of weight at least $m$, where $q=\sum_{l=m}^D x_l$. Let $M$ be the prefix length and $x'_l$ the number of its terms of weight $l$; $x'_0=1$. Then
$$
                         b_r(M)=\sum_{l=0}^r x'_l.
 \tag{10}
$$
Indeed a degree-$r$ monomial is a divisor precisely when multiplying it by $y^{D-r}$ gives a prefix member, since replacing any extra factors by $y$ can only move a term earlier.

Among monomials of weight at least $m$, the $m$ largest factors give consecutive blocks indexed in colex order on $u_1,u_2,\ldots$. At weight $l\ge m$ the number of terms in the first $s$ blocks is exactly $F_{m\to l}(s)$ (including $s$ for $l=m$), by iteration of the block calculation in §2. Thus all $q$ high-weight terms of our prefix fit within the first $x_m$ blocks, since $x_l\le F_{m\to l}(x_m)$. If the final block has index $s$, its first term already has weight $m$, by filling the other positions with $y$. So $x'_m=s\le x_m$.

For $l<m$ the weight-$l$ terms after omitting $y$ are exactly the degree-$l$ divisors of those first $s$ block indices. Deleting factors gives earlier terms; conversely the non-$y$ factors of any earlier weight-$l$ term can be extended to a degree-$m$ index by filling with $u_1$, which still gives an index no later than the last one. To see this directly, compare the factor lists in decreasing order. If the first $l$ factors tie, the filler $u_1$ is at most each remaining factor of the last index. Therefore by (2) and Macaulay growth $x'_l\le x_l$ for $l\le m$. From (10) and the unchanged high-weight total,
$$
 \begin{aligned}
 M+b_i(M)&=C(x')\le C(x)\le n,\\
 M+b_i(M)-b_j(M)-b_{d-j}(M)&=G(x')\ge G(x)\ge\delta.
 \end{aligned}
$$
This proves necessity of the lower bound; if $h_j\ge n$ simply use $M=0$.

For any feasible $M>0$ take the apolar algebra of
$$
              \sum_{T} z_T\, y^{i-1} T
                   +\sum_{a=1}^{n-M-b_i(M)} w_a^d ,
 \tag{11}
$$
with the $T$ running through the prefix, all $z_T,w_a$ fresh variables. The apolar algebra is the ring of constant-coefficient differential operators modulo those killing the form; differentiation to a scalar provides the perfect pairing. The divisors of degree $l\le D$ of the $y^{i-1}T$ are exactly those of the prefix: any extra $y$ needed in a divisor can be substituted for another factor of $T$ while staying in the prefix. For $i\le r\le d-i$ the degree-$r$ operators on old variables alone thus give dimension $b_r(M)$, since distinct monomial operators acting nontrivially on a fixed term give distinct monomials. Those involving one $z_T$ differentiation give the pure old-variable monomials of degree $d-r$, of dimension $b_{d-r}(M)$. Two such differentiations give zero. The pure powers each add one, independently. In particular the degree-$i$ dimension is $n$ and the degree-$j$ dimension is the expression in (1). For $M=0$ use $n$ pure powers alone.

## 6. Simultaneous minimization and the rest of each interval

The feasible $M$ form an initial interval. Read the colex list up to the largest feasible $M$ and track the drop $M+b_i(M)-b_j(M)-b_{d-j}(M)$. By (10) a term of weight $r$ adds
$$
                    \mathbf 1_{r\ge d-j+1}-\mathbf 1_{i+1\le r\le j}.
$$
Starting at zero, the drop reaches every integer through its maximum. This proves all intermediate values up to $h_j=n$.

Group consecutive terms with the same tail in $u_2,u_3,\ldots$. For a tail of degree $p$ the weights increase through $p,\ldots,D$ by filling the remaining slots with $y,u_1$. The net increment on $p,\ldots,r$ is the difference between its intersection counts with $[d-j+1,D]$ and $[i+1,j]$. This is nonpositive for every $j$ when $p+r\le d+1$, and nonnegative for every $j$ when $p+r\ge d+1$: reflection $v\mapsto d+1-v$ exchanges the two intervals and carries each counted high value to a counted low one in the first case, each low to a high one in the second. A complete block always has nonnegative increment, zero if $p\le i+1$.

Within a block the increments are first nonpositive and then nonnegative. Thus the maximum on a possibly truncated block is at one of its endpoints, counting the position before the block. Retain all complete blocks, and either retain or omit the last incomplete part by the sign test above, with either choice in a tie. This gives a common maximizing prefix for all drops. If the feasible list is empty apart from $M=0$, use that choice.

For values $s\ge n$ of $h_j$, Macaulay gives the upper bound in (1). Start with the first $F_{i\to j}(n)$ degree-$j$ monomials and put $y=1$. This is a finite order ideal of monomials in the $u$ variables (closed under divisors), with exactly $n$ of degree at most $i$ by (2) and (10). By removing maximal monomials of degree above $i$ trim to any size $s\in[n,F_{i\to j}(n)]$ while retaining this low part.

Realize the resulting order ideal as a Cartesian set of projective points in the chart $y=1$: to each exponent vector $\alpha$ associate $(1,\alpha_1,\ldots,\alpha_b)$, using all $b$ variables that occur. Its evaluation rank at degree $l$ is the number of retained monomials of degree $\le l$. Indeed the Newton polynomials $\prod_k\prod_{a=0}^{\beta_k-1}(u_k-a)$ form a degree-filtered basis. Those with $\beta$ outside the order ideal vanish on it, and those inside give triangular evaluations with nonzero diagonal, using any order extending divisibility. Let $\xi$ denote the linear forms with the point coordinates. For the inverse polynomial $\sum_\xi \xi^d$ the degree-$r$ dimension for $r\le j$ is the evaluation rank at $r$: the powers $\xi^{d-r}$ are independent since $d-r\ge j$ and evaluation is already onto at $j$. This gives $h_i=n$, $h_j=s$. Choosing $j=\lfloor d/2\rfloor$ without trimming realizes the upper endpoints simultaneously, by (2).

All characteristic restrictions in this proof are met by the stated hypothesis. In particular the derivative and binomial constants in §§2–4, the polarizations and apolarity in degrees through $d$, and the Newton diagonal factors are valid. The extension to an algebraic closure was for necessity; all realizing forms are defined over the given field.

## 7. Adjacent drops

When $j=i+1$, let $B_l(q)$ count the degree-$l$ divisors of the first $q$ monomials of degree $D$ (the same numerical function as $b_l$). For any $\delta>0$ put
$$
         q_*=\min\{q\ge1:q-B_{i+1}(q)\ge\delta\}.
$$
This exists since at $q=N_D(a)$ the shadow has size $N_{i+1}(a)$, with $D>i+1$. Then the least value of $h_i$ allowing $h_i-h_{i+1}\ge\delta$ is
$$
                    \sum_{l=0}^D B_l(q_*)+\sum_{l=0}^i B_l(q_*).
 \tag{12}
$$
Indeed $m=D$ here, so any certificate (3) has $x_D\ge q_*$ and $x_l\ge B_l(q_*)$ by (2). Conversely these shadow counts form a certificate and §5 applies.

For the first strict drop, $q_*=i+3$, with $B_l(q_*)=\min(l+1,i+3)$ by the first monomials on two variables. Thus the exact threshold is
$$
             h_i\ \ge\ \binom{i+2}2+\binom{i+3}2+(d-2i-1)(i+3)
                =d(i+3)-i^2-3i+1.
$$
This exceeds [Migliore, Nagel and Zanello, Proposition 2.6](https://arxiv.org/pdf/0801.1569#page=6) by $\binom{i+2}2$. In their Example 2.5 from Bernstein and Iarrobino, $d=16$, $h_7=91$, $h_8=90$; not only is $90$ optimal given $91$, but $91$ is the least entry in degree seven allowing a drop. At $i=1$ the threshold is $4d-3$; compare [Ahn and Shin](https://doi.org/10.1016/j.jalgebra.2017.01.008) for nonunimodality with the hypothesis that the first entry dominates the internal entries.

In fact the threshold is attainable with $h_{r-1}-h_r=1$ at **every** step $2\le r\le i+1$. Take an order ideal on two variables with degree counts
$$
     x_l=\begin{cases}
       \min(l+1,i+3)&0\le l\le D,\\
       d+3-l&D< l\le d-1 ,
     \end{cases}
$$
for instance the first $x_l$ monomials in each degree in order of increasing exponent of the second variable. Homogenize each to degree $d-1$ with a third variable and sum the resulting terms each multiplied by its own fresh variable. As in (11), with $C_l=\sum_{a=0}^l x_a$ the entries are $h_r=C_r+C_{d-r}$ for $1\le r\le d-1$. This gives (12) at the first drop, and $h_{r-1}-h_r=x_{d-r+1}-x_r=1$ in the indicated range.

Consequently the least codimension for $h_1>h_2>\cdots>h_{\lfloor d/2\rfloor}$ is
$$
       \begin{cases}
          f^2+4f+1 & d=2f,\\
          f^2+5f+3 & d=2f+1.
       \end{cases}
$$
Take $i=f-1$ and add $i-1$ to the adjacent threshold. Larger codimensions follow by appending pure powers; see also [Bezerra et al., Corollary 2.4](https://arxiv.org/pdf/2206.05572v3#page=5) for existence in large codimension. This is not the least codimension for unrestricted nonunimodality.

## Reviewed companion from the December campaign

# K1585: PASS; existing-entry support only  Source: pinned campaign 3354ebe, algebra/stanley-r401-all-adjacent-hilbert-drop-square-zero-ideal.md. Target: R401.  ## Scope Intrinsic unique square-zero ideal of each extremal adjacent Hilbert drop, char0 or p>d; exact coefficient quotient and self-dual residual. Not classification of extensions.  ## Proof audit Use pinned R401 contraction bounds and saturation at minimum h_i. Colex shadow predecessor identity and Green at i+2 give injection down to degree i by levelness, recover all c_l. Cross-kernel products vanish because generic Q injects on local coefficient quotient. Radical isotropic dimension and directional kernel sum force equality M; square zero and opposite degree dimensions force full profile C_l; perfect pairing gives exact graded dual and converse via homogenized colex prefix. Uniqueness by generic W_P subset J_i=L_i and dimension M.  ## Literature audit Migliore–Nagel–Zanello 0801.1569 Prop2.6/Ex2.5 partial adjacent analysis; numerical optimum prior R401. Not first numerical theorem; retain existing Lean extent.  Targeted current solved-conjectures, AI catalogue, primary source searches did not locate an exact equivalent; independent audit not external refereeing. See [stanley-r401-all-adjacent-hilbert-drop-square-zero-ideal](supporting/stanley-r401-all-adjacent-hilbert-drop-square-zero-ideal.md).
