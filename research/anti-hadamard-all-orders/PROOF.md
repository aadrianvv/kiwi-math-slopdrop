# Anti-Hadamard matrices and consecutive binary determinants at every order

*Research draft, 13 December 2026. For independent review.*

All logarithms in the estimates are to base two. Write $\chi_1(n)$ and $\chi_2(n)$ for the largest absolute inverse entry among invertible $n\times n$ matrices with entries in $\{0,1\}$ and $\{-1,1\}$, respectively. Let $b(n)$ be the largest integer such that every integer from $0$ to $b(n)$ is the determinant of an $n\times n$ binary matrix.

**Theorem.** For all sufficiently large $n$, each of $\chi_1(n),\chi_2(n),b(n)$ is at least
$$
2^{\frac12 n\log n-n-O(n^{0.69}\log n)}.
$$
All three logarithms therefore equal $\frac12 n\log n-n+o(n)$. The binary inverse bound already holds among matrices of determinant one.

Graham and Sloane [1] studied the extremal inverse problem. Alon and Vũ [2, Main Theorem and §2.1] established the leading term and obtained the displayed linear correction on dyadic orders, with $-2n-o(n)$ in their all-order lower bound. For consecutive binary determinants, Shitov [3] proved an interval up to $\exp(\frac12 n\ln n-7n\ln\ln n)$ using their construction. We obtain both conclusions from a single binary system that produces the consecutive powers of a large integer. The arithmetic idea of encoding determinant digits is indebted to [3]. The amplifier below uses a Walsh transform, but it does not require either of the earlier lower bounds as a black box.

For comparison, Hadamard's inequality applied to a bordered sign matrix gives the usual absolute bound $(n+1)^{(n+1)/2}/2^n$ on binary determinants. Cramer's rule gives $\chi_1(n)\le n^{n/2}/2^{n-1}$. Every nonsingular sign matrix has determinant divisible by $2^{n-1}$, by subtracting one row from the rest, so $\chi_2(n)\le (n-1)^{(n-1)/2}/2^{n-1}$.

## 1. Two matrices

Take $s=4^r\ge16$ and an odd prime $p$, and put $t=p+1$, $D=\sqrt{s}/2$. Write $\lambda$ for the quadratic character modulo $p$, with $\lambda(0)=0$, and put $\sigma=\lambda(-1)$. We use the Paley conference matrix $C$ indexed by $\mathbb F_p\cup\{\infty\}$:
$$
C_{ij}=\lambda(i-j)\quad(i,j\in\mathbb F_p),\qquad
C_{\infty,j}=1,\quad C_{i,\infty}=\sigma,\quad C_{\infty,\infty}=0
$$
for finite $i,j$ in the middle two rules. Thus $C$ vanishes on the diagonal, has signs elsewhere, and
$$
C C^\top=pI,\qquad C^2=\sigma p I.
$$
Indeed $C^\top=\sigma C$, and for $i\ne j$ the finite-row correlation sum is $-1$: the map $k\mapsto(i-k)/(j-k)$ runs through all field elements except one as $k\ne j$ varies. We may number the indices from $1$ to $t$ in any fixed order.

Next put $V=\mathbb F_2^{2r}$ and let $Q_{av}=(-1)^{a\cdot v}$, so $Q^2=sI$. Take an invertible linear transformation $\pi$ acting as a single cycle on $V\setminus\{0\}$, for instance multiplication by a generator of $\mathbb F_s^\times$ in a binary basis. Write $Pe_a=e_{\pi(a)}$. On splitting $a=(u,v)$ into two $r$-bit halves put $\epsilon_a=(-1)^{u\cdot v}$. Define
$$
H=\frac1{\sqrt{s}} QP\operatorname{diag}(\epsilon)Q .
$$
Every entry is a sign, since
$$
\sum_{u,v\in\mathbb F_2^r}(-1)^{u\cdot v+b\cdot u+c\cdot v}
=2^r(-1)^{b\cdot c}
$$
and $\pi$ is linear. Crucially,
$$
QH=\sqrt{s}\,P\operatorname{diag}(\epsilon)Q. \tag{1}
$$
Thus $H$ acts in Walsh coordinates as a signed cyclic shift times $\sqrt{s}$ on the nonconstant modes. Write the nonzero indices in cycle order as $a_1,\ldots,a_L$, $L=s-1$, with $a_{L+1}=a_1$. Abbreviate $\epsilon_{a_i}$ to $\epsilon_i$ and put $q_v=Q_{a_1 v}$.

## 2. A binary system generating powers

**Lemma.** Define the signed integers
$$
R=(\sigma p D^2)^{(s-2)/2}\prod_{i=1}^{L-1}\epsilon_i,\qquad
z=DR.
$$
There is a binary square matrix $U$ of order $st+O(t\log(st))$, with $\det U=1$, whose first row reads $w=1$ and whose other rows are homogeneous equations. Its solution with right-hand side $e_1$ has designated coordinates
$$
u_0=w=1,\quad u_1=z,\quad \ldots,\quad u_t=z^t.
$$
Here and below saying that a row reads $w=1$ means its only nonzero coefficient is a one in the first column.

### 2.1. Equations

Besides the input $w$, use $st$ variables $x_{jv}$ for $1\le j\le t$, $v\in V$. In each color $j$ the row indexed by $v=0$ imposes
$$
S_j=\sum_{v\in V}x_{jv}=0.
$$
Let $Y_i$ be the column vector with entries
$$
Y_{i,j}=\sum_{v\in V}Q_{a_i v}x_{jv}.
$$
These are notation, not extra variables. For $1\le j\le t$ define the helpers
$$
u_j=\frac{\sqrt{s}}4\,\sigma p\,\epsilon_{L-1}\epsilon_{L-2}
\sum_{v:Q_{a_{L-2}v}=1}x_{jv}.
\tag{2}
$$
On $S=0$ this says $u_j=(\sqrt{s}/8)\sigma p\,\epsilon_{L-1}\epsilon_{L-2}Y_{L-2,j}$. The multiplier in (2) is integral. Put $u=(u_1,\ldots,u_t)^\top$ and let $J$ be the lower shift on $t$ coordinates, so $Ju=(0,u_1,\ldots,u_{t-1})^\top$.

The $st$ by $st$ main binary matrix $M$ has diagonal blocks $I_s$ and off-diagonal blocks
$$
M_{jk}=\tfrac12(\mathbf1\mathbf1^\top-C_{jk}H).
$$
For each $v\ne0$, impose the row
$$
(Mx)_{jv}-q_v\,G_j=0,\qquad
G=e_1w+Ju-\epsilon_L C u. \tag{3}
$$
The extra term will cancel the last-to-first feedback and feed one color into the next.

### 2.2. Binary implementation

All helper definitions can use binary equations with a unit pivot on the newly defined variable. A row $y+\sum_{i\in I}x_i=0$ gives a negative sum of distinct coordinates; a further row $y'+y=0$ gives its positive copy. Repeating negations provides as many fresh signed copies as needed. Doubling by adding two copies, followed by ordinary binary expansion, realizes multiplication by an integer $k$ at cost $O(1+\log(1+|k|))$ new variables and rows after the initial sum. Thus (2) costs $O(t\log(st))$ in all.

In (3) the coefficients of $w$ and the $u_j$'s have absolute value at most two. Reserve two copies of each sign of each of these coordinates, distinct from all main variables. For each row include the appropriate copies with coefficient one; the copies can be reused in different rows. This costs $O(t)$ more. Order the input first, main coordinates next (with the row order matching the variable order), and helpers last in order of definition. The helper block is unit lower triangular; eliminating it leaves (2) substituted in (3) **with no determinant factor**.

### 2.3. Exact determinant and the output

Expand along the input row to calculate the determinant, setting $w=0$ in the remaining homogeneous system. On $S=0$ the vector $Mx-qG$ has each color sum zero, by (1) at frequency zero and the fact that $\sum_v q_v=0$. Consequently the omitted $v=0$ equation in each color is redundant on this subspace.

More precisely, changing input coordinates $x_{jv}$ to $(S_j,(x_{jv})_{v\ne0})$ in each color has determinant one, with the zero position first. The $S_j$ rows are identity rows in these coordinates. The remaining determinant is that of the restricted map $x\mapsto Mx-qG$ on the space of color sums zero, using the same nonzero-position coordinates on domain and codomain. Changing both sides to nonconstant Walsh coordinates is a similarity and costs no factor.

With the input $w$ restored, (1) turns the full equations on this space into
$$
\begin{aligned}
Y_1-D\epsilon_L C Y_L &= s(e_1w+Ju-\epsilon_L C u),\\
Y_i-D\epsilon_{i-1} C Y_{i-1}&=0\qquad(2\le i\le L).
\end{aligned} \tag{4}
$$
The rows $2,\ldots,L$ have a unit block lower triangular submatrix on $Y_2,\ldots,Y_L$, so substituting them into the first row is an exact Schur complement with determinant multiplier one. By $C^2=\sigma p I$ they give
$$
Y_L=R Y_1,\qquad
Y_L=\sigma p D^2\epsilon_{L-1}\epsilon_{L-2}Y_{L-2}.
$$
In particular (2) gives $u=Y_L/(2\sqrt{s})$ after these substitutions. Hence $su=DY_L$, cancelling the two feedback terms in (4). The remaining equation is
$$
(I-zJ)Y_1=s e_1 w.
$$
Its determinant is one. This proves $\det U=1$, including the sign. Furthermore,
$$
u=z(e_1w+Ju),
$$
which proves the stated power sequence. $\square$

## 3. Consecutive determinant values

For any integer $h$ with $|h|<|z|^t$, choose signed digits $d_j$, $|d_j|<|z|$, with
$$
h=\sum_{j=0}^{t-1}d_j z^j .
$$
The signs absorb both the sign of $h$ and the powers of the sign of $z$. A helper coordinate equal to $\sum_j d_j u_j$ costs only $O(t+\log |z|)$ further rows and columns. Indeed, for each binary bit of the digits form one signed subset sum of the $u_j$'s using the available copies. Combine these sums from highest to lowest by doubling the accumulator and adding the next sum. This is a cost per bit, **not** per digit per bit.

Before the last modification the extended system still has determinant one, and that output coordinate is $h$ on right-hand side $e_1$. Replace the first row by the unit row selecting the output coordinate. By the cofactor formula the new determinant is exactly $h$. Since $\log |z|=O(s\log(st))$, the order in this application is
$$
st+O((s+t)\log(st)). \tag{5}
$$
The same bound permits adding a fixed number of lists of signed powers-of-two multiples of any selected coordinates, through bit $\lceil\log |z|\rceil$.

## 4. Every order, with the linear term

Fix a sufficiently large desired order $n$ and choose
$$
s=4^{\lfloor(\log_4 n)/3\rfloor},\qquad
X=(n-n^{0.69})/s-1 .
$$
Thus $s\asymp n^{1/3}$ and $X\asymp n^{2/3}$. By Baker–Harman–Pintz [4, Theorem 1] there is a prime $p\in[X-X^{0.525},X]$. No progression restriction is needed: the construction works for either sign of $\sigma$. With $t=p+1$ and $N=st$,
$$
n^{0.69}\le n-N\le n^{0.69}+s X^{0.525}=O(n^{0.69}),
$$
since $1/3+(2/3)0.525=41/60<0.69$. The overhead in (5) is $O(n^{2/3}\log n)=o(n^{0.69})$. We can therefore pad by identity blocks to exactly $n$.

The output has logarithm
$$
\begin{aligned}
\log |z|^t
 &= t\log D+t(s-2)\bigl(\tfrac12\log(sp)-1\bigr)\\
 &= \tfrac12 N\log N-N+O((s+t)\log N)\\
 &= \tfrac12 n\log n-n+O(n^{0.69}\log n).
\end{aligned}
$$
Here $sp=N(1-1/t)$; replacing $\log(sp)$ by $\log N$ costs $O(N/t)=O(s)$ in the whole expression. The lost main coordinates cost $O((n-N)\log n)=o(n)$, not merely $o(n\log n)$. The lemma and §3 now prove the claims about $\chi_1(n)$ and $b(n)$.

Finally apply the binary construction at order $n-1$. For any invertible binary $A$ the sign matrix
$$
\begin{pmatrix}1&\mathbf1^\top\\\mathbf1&\mathbf1\mathbf1^\top-2A\end{pmatrix}
$$
has lower-right inverse block $-A^{-1}/2$ by the Schur complement. This proves the claim for $\chi_2(n)$. $\square$

## References

1. R. L. Graham and N. J. A. Sloane, [*Anti-Hadamard matrices*](https://doi.org/10.1016/0024-3795(84)90090-9), Linear Algebra and its Applications **62** (1984), 113–137. [Author copy](https://mathweb.ucsd.edu/~ronspubs/84_03_anti_hadamard.pdf).
2. N. Alon and V. H. Vũ, [*Anti-Hadamard matrices, coin weighing, threshold gates, and indecomposable hypergraphs*](https://doi.org/10.1006/jcta.1997.2780), Journal of Combinatorial Theory, Series A **79** (1997), 133–160. [Author copy, §2](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=4).
3. Y. Shitov, [*The range of 0–1 determinants is large*](https://www.researchgate.net/publication/397595060_The_range_of_0-1_determinants_is_large), November 2025 preprint, DOI 10.13140/RG.2.2.32216.35842.
4. R. C. Baker, G. Harman and J. Pintz, [*The difference between consecutive primes, II*](https://doi.org/10.1112/plms/83.3.532), Proceedings of the London Mathematical Society **83** (2001), 532–562. [Theorem 1](https://www.cs.umd.edu/~gasarch/BLOGPAPERS/BakerHarmanPintz.pdf#page=1).

