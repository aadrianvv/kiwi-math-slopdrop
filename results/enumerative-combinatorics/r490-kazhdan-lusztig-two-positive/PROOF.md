# A counterexample to Pylyavskyy’s conjecture on Kazhdan–Lusztig immanants

> **Verification campaign (2026-12):** VERIFIED (internal review) — [report](../../../review/reports/r490.md). This is not peer review or formal verification.

Proposed proof. See the [scope and literature review](../../../review/reports/r490.md) and the [extension to every order](ALL-ORDERS.md).

**Theorem.** There is a strictly 2-positive matrix of size six on which the Kazhdan–Lusztig immanant indexed by $321654$ is negative. This permutation avoids $123$. In contrast, every $123,2143$-avoider indexes a 2-positive immanant, also after any nonzero repeated-row and repeated-column specialization.

Here $k$-positive means **strictly positive minors of sizes $1,\ldots,k$**, with no hypothesis on larger minors. A $k$-positive polynomial is strictly positive on these matrices.

This refutes Pylyavskyy’s conjecture (November 2018, reported as [Chepuri–Sherman-Bennett, Conjecture 1.3](https://arxiv.org/pdf/2002.07851#page=2)) and hence both [Conjectures 4.1 and 4.3 of their later paper](https://www.numdam.org/item/10.5802/alco.257.pdf#page=13): use $k=2$ and $m=n=6$, with both index multisets $[6]$. It does not refute Conjecture 4.2, which assumes positivity of the unspecialized immanant. The positive statement removes the additional $1432,3214$ exclusions in [Corollary 5.6 of the first preprint](https://arxiv.org/pdf/2002.07851#page=16). The counterexample contains $2143$, so is outside those positive results. These are individual Kazhdan–Lusztig immanants, not the class-function monomial immanants of Stembridge’s separate question.

## 1. Coordinates and the subword formula

Use [Definition 1.1](https://arxiv.org/pdf/2106.09150#page=1):
$$
 \operatorname{Imm}_v(A)=
 \sum_{u\in S_n}(-1)^{\ell(u)-\ell(v)}P_{w_0u,w_0v}(1)
 \prod_{a=1}^n A_{a,u(a)},
$$
with $w_0$ the reversing permutation, $\ell$ inversion length and $P$ the Kazhdan–Lusztig polynomials. Put $w=w_0v$.

For $1\le i,j<n$ choose parameters $X_{ij}>0$. Start $A$ with all entries one. For each pair multiply the entries of one rectangle by $X_{ij}$:

* if $i\le j$, take the first $i$ rows and first $n-j$ columns;
* if $i>j$, take the last $n-i$ rows and last $j$ columns.

The local ratios are exactly
$$
 \frac{A_{i,n-j}A_{i+1,n-j+1}}{A_{i,n-j+1}A_{i+1,n-j}}=X_{ij}.
$$
All other two-by-two ratios telescope over rectangles, so $X_{ij}>1$ for all $i,j$ gives strict 2-positivity. Conversely every positive-entry matrix with these local ratios is this $A$ up to positive row and column scalings (its entrywise quotient has all adjacent ratios one). Such scalings only multiply the immanant by a common positive factor.

For $x=w_0u$ the weight of $u$ is
$$
 W(x)=\prod_{i,j} X_{ij}^{r_{ij}(x)},\qquad
 r_{ij}(x)=\min(i,j)-\#\{a\le i:x(a)\le j\}.
$$
Indeed the exponent counts entries used in the specified rectangle.

Whenever $w$ is 321-hexagon-avoiding, for any reduced word $s_{a_1}\cdots s_{a_L}$ of $w$ we have
$$
 \operatorname{Imm}_v(A)=
 \sum_{J\subseteq [L]}(-1)^{L-|J|} W(x_J),                 \tag{1}
$$
where $x_J$ is obtained from the identity list by swapping adjacent positions $a_h,a_h+1$ at the selected steps $h\in J$ in order. Indeed [Billey–Warrington, Theorem 1, parts 1 and 2](https://arxiv.org/pdf/math/0005052#page=2) at $q=1$ counts exactly these masks by product, and length parity is word parity.

## 2. The counterexample

Take $v=321654$, a union of two decreasing runs. Its value complement $w=456123$ has the reduced word
$$
  3,\ 2,\ 1,\ 4,\ 3,\ 2,\ 5,\ 4,\ 3
$$
in simple-reflection indices: the product has nine inversions. It avoids $321$ and cannot contain an eight-letter hexagon pattern, so (1) applies.

Put
$$
 X_{11}=X_{55}=M,\qquad X_{22}=2,\qquad X_{33}=1+\varepsilon,
$$
and all other parameters one. We claim
$$
 [M^2]\operatorname{Imm}_v(A)=-\varepsilon+O(\varepsilon^2).
$$
Here the immanant has degree at most two in $M$, since $r_{11},r_{55}\le1$. For its quadratic coefficient we must select steps 3 and 7, the unique $s_1$ and $s_5$: otherwise $x(1)=1$ or $x(6)=6$, and selecting both forces both inequalities $x(1)\ne1$, $x(6)\ne6$.

Each remaining optional step contributes the difference “swap minus omit.” Write $x_i$ for the entries of the list at the stage just **before** the step being differenced, and $[P]$ for an indicator. Work backwards:

1. The last $s_3$ does not affect $r_{22}$. The constant in $\varepsilon$ cancels. The coefficient of $\varepsilon$ becomes
   $2^{r_{22}}([x_4>3]-[x_3>3])$
   since $r_{33}$ counts the entries $>3$ among the first three.
2. The preceding $s_4$ sees $x_5=6$ from the forced $s_5$. Thus the expression becomes $2^{r_{22}}[x_4\le3]$, unaffected by that forced step.
3. The second $s_2$ has $x_2=1$ from the forced $s_1$. As $r_{22}$ counts the entries $>2$ in the first two positions, differencing gives
   $2^{[x_1>2]}[x_3>2][x_4\le3]$.
4. The middle $s_3$ replaces the last two factors by
   $[x_4>2][x_3\le3]-[x_3>2][x_4\le3]$.
   Just before the first $s_4$, $x_5=5$ and $x_4\in\{3,4\}$. Consequently differencing in this $s_4$ gives
   $2^{[x_1>2]}[x_3>2][x_4=3]$.
5. After the forced $s_1$, this is nonzero only when the initial $s_3$ was chosen and the first $s_2$ omitted. Then $x_1=2$ and the value is one. Its sign is negative.

This proves the claim. Choose $\varepsilon>0$ sufficiently small, then $M>1$ sufficiently large. The immanant is strictly negative. By continuity we can increase every remaining unit parameter slightly to obtain strict 2-positivity, as required.

**Explicit rational instance (optional).** A separate concrete choice is
$X_{11}=X_{55}=5$, $X_{22}=11/10$, $X_{33}=101/100$, all other $X_{ij}=1+10^{-9}$. The 512 masks give
$$
 -0.006259749013<\operatorname{Imm}_v(A)<-0.006259749012.
$$
The accompanying [integer replay](check.py) also checks all order-one and order-two minors. No computation is needed for the existential proof.

## 3. A positive boundary

Suppose $v$ avoids $123$ and $2143$, so $w$ avoids $321$ and $3412$. Every reduced word of $w$ uses each generator at most once ([Tenner, Theorem 4.3](https://sites.math.washington.edu/~billey/classes/561.fall.2019/past.articles/tenner.pdf#page=7)). Indeed each swap in a reduced word increases inversions. No symbol can move both left and right, since it would then cross a smaller and a larger symbol, leaving a decreasing triple. Thus the number of uses of $s_i$ is the number of symbols initially right of cut $i$ that finish on its left. If at least two moved across, there would be two such symbols on the left and two displaced smaller ones on the right; each pair must be increasing to avoid $321$, giving $3412$. In particular the word is hexagon-free (the hexagon factor needs repeated generators), and (1) applies.

For any mask $J$, $r_{ij}(x_J)$ is either zero or one. When $i\le j$ it is one just if the selected word contains
$s_j,s_{j-1},\ldots,s_i$ in that order: this is exactly the passage of a symbol from beyond $j$ to a slot at most $i$, since each cut can be used only once. When $i>j$ use $s_j,s_{j+1},\ldots,s_i$ instead, moving a symbol from the first $j$ slots past $i$. Each condition is either impossible or inclusion in $J$ of a particular set of word positions.

Write $X_{ij}=1+q_{ij}$. In (1), the coefficient of any squarefree product of $q$’s is therefore zero if one of the required passages is impossible, and otherwise
$$
 \sum_{J\supseteq U}(-1)^{L-|J|},
$$
where $U$ is the union of the required position sets. This is one if $U=[L]$ and zero otherwise. No nonsquarefree terms occur. In particular the product of the diagonal $q_{ii}$ for generators used by the word has coefficient one, proving strict positivity for $X_{ij}>1$.

Finally take submatrices on weakly increasing row and column lists with repetition, as in Conjecture 4.3. In a strictly 2-positive ambient matrix the resulting $q_{ij}$ are positive except where the relevant consecutive row or column indices coincide; those coordinates are identically zero. If no monomial survives these forced zeroes, the specialization vanishes for **every** positive-entry ambient matrix by the same polynomial formula and positive row and column scaling, hence is identically zero. Otherwise the surviving monomial gives strict positivity throughout the asserted domain.
