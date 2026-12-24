# Counterexamples at every order of positivity

Research draft, pending external review. Companion to the [order-two counterexample](PROOF.md), in the same conventions for Kazhdan–Lusztig immanants.

**Theorem.** For every $k\ge2$, put $n=3k$ and let $v_k$ be the direct sum of $k$ copies of $321$. Then $v_k$ avoids $12\cdots(k+1)$ but $\operatorname{Imm}_{v_k}(A)<0$ for some strictly $k$-positive $n\times n$ matrix $A$ (all minors of orders $1,\ldots,k$ positive). Thus the failure of [Pylyavskyy’s conjecture](https://arxiv.org/pdf/2002.07851#page=2) occurs at every order except one. At order one the only allowed permutation is the reversing permutation, whose immanant is a single monomial.

## 1. An identity with repeated anchors

Let $v\in S_n$ have no decreasing subsequence of length $p+1$, let $d_p=p\cdots 21$, and let $v'=d_p\oplus v$ denote direct sum (the second list has all entries increased by $p$). For an arbitrary $n\times n$ matrix $Y$ form
$$
 B_p(t,Y)=
 \begin{pmatrix}J_{p,p}&J_{p,n}\\J_{n,p}&J_{n,n}+tY\end{pmatrix},
$$
where $J$ denotes an all-ones block. Then
$$
 \operatorname{Imm}_{v'}(B_p(t,Y))=t^n\operatorname{Imm}_v(Y).       \tag{1}
$$

Indeed every decreasing subsequence of $v'$ stays in one block. By [Rhoades–Skandera, *Kazhdan–Lusztig immanants and products of matrix minors, II*, Proposition 1](https://mathweb.ucsd.edu/~bprhoades/kl2j.pdf#page=6), the immanant of $v'$ vanishes on every matrix with $p+1$ equal rows, not necessarily consecutive. Expand the last $n$ rows multilinearly, each as an all-ones row plus $t(0,Y_{i,*})$. Choosing the ones row even once kills the term, by the $p$ identical rows already present.

For the surviving term only block-preserving permutations $u=u_0\oplus u_1$ can contribute since the lower-left block is now zero. A nonzero coefficient requires $u\ge v'$ in Bruhat order, since left multiplication by the longest element reverses order. Within this parabolic subgroup the comparison is componentwise by the sorted-prefix test. Hence $u_0=d_p$ and $u_1\ge v$. Length differences reduce to $\ell(u_1)-\ell(v)$.

Write $w_0^{(a)}$ for the longest element of $S_a$. The two lists $w_0^{(n+p)}u$ and $w_0^{(n+p)}v'$ start with the same $n+1,\ldots,n+p$ and continue with $w_0^{(n)}u_1$ and $w_0^{(n)}v$, respectively. Each common initial entry can be cancelled, preserving the Kazhdan–Lusztig polynomial: the first position agrees, with no inversions from the left and the same number from the right. Use [Henderson, Propositions 2.1–2.2](https://arxiv.org/pdf/math/0501054#page=11), the latter giving the Billey–Warrington cancellation. Thus the coefficients are exactly the smaller immanant’s, proving (1).

## 2. Raising the order by one

Suppose $A$ is strictly $k$-positive, $k\le n$, and $\operatorname{Imm}_v(A)<0$. First set
$Y_{ij}=R^{i+j}A_{ij}$ for $1\le i,j\le n$. These are positive row and column scalings, so the sign of every immanant is unchanged.

**One anchor.** For large enough $R$, then small enough $t>0$, $B_1(t,Y)$ is strictly $(k+1)$-positive. To see this, append a zero row and column with index zero at the **start** of $Y$, calling the extension $\widehat Y$. The matrix is $J+t\widehat Y$. Entries are positive. Select any rows $i_0<\cdots<i_h$ and columns $j_0<\cdots<j_h$ with $1\le h\le k$. Subtract the first selected row from the others, then the first selected column from the others. The determinant has leading candidate
$$
 t^h\det\left(
 \widehat Y_{i_a j_b}-\widehat Y_{i_a j_0}
 -\widehat Y_{i_0 j_b}+\widehat Y_{i_0 j_0}
 \right)_{a,b=1}^h+O_R(t^{h+1})
$$
with positive cofactor sign (the constant one is in the upper-left corner). Dividing row $a$ in the displayed determinant by $R^{i_a}$ and column $b$ by $R^{j_b}$ leaves a matrix tending to $(A_{i_a j_b})_{a,b=1}^h$, as all nonzero correction terms use a strictly smaller index. That minor is strictly positive. This works with neither, either, or both selected index sets containing zero. There are only finitely many choices, proving the assertion.

**Repeated anchors and smoothing.** The matrix $B=B_p(t,Y)$ duplicates the first row and column of $B_1(t,Y)$ in order. Its minors through order $k+1$ are nonnegative, with at least one strictly positive minor of each such size. By (1) its indicated immanant is negative.

Put $S_\delta=(\delta^{(i-j)^2})_{1\le i,j\le n+p}$. For all sufficiently small $\delta>0$ every minor of $S_\delta$ is positive: the determinant term pairing the indices in increasing order uniquely minimizes the exponent by strict rearrangement, and has positive sign. Also $S_\delta\to I$. Cauchy–Binet applied twice shows that every minor through order $k+1$ of $S_\delta B S_\delta$ is strictly positive, since the middle factor provides at least one strictly positive minor at that order and none negative. By continuity $\operatorname{Imm}_{v'}$ stays negative for small enough $\delta$. This proves the lift.

## 3. Iteration

Every $v_k$ has longest decreasing subsequence of length three and longest increasing subsequence of length $k$. Start with the [strict six-by-six example](PROOF.md) and repeatedly apply the lift with $p=3$, obtaining $v_{k+1}=321\oplus v_k$ as claimed. Neither a dimension-minimality assertion nor an assertion about class-function immanants is needed.
