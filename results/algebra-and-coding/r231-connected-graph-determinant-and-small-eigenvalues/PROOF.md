# Connected graph determinants and small adjacency eigenvalues

> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/r231.md). This is an internal review of a proposed proof, not a formal verification or external peer review.

All logarithms in estimates are to base two. A graph here is finite, simple and undirected. Its determinant is that of its adjacency matrix.

**Theorem.** There is an absolute constant $C$ such that for every sufficiently large $n$, put
$$
B_n=2^{\frac12 n\log n-n-Cn^{0.82}\log n}.
$$
For each integer $m$ with $|m|\le B_n$, there exists a **connected** graph of order $n$ and determinant $m$ if and only if
$$
\begin{array}{ll}
n\text{ odd}:&m\equiv0\pmod2,\\
n\text{ even}:&m\equiv0\ \text{or}\ (-1)^{n/2}\pmod4 .
\end{array} \tag{1}
$$
In the same range, symmetric binary matrices with diagonal entries allowed realize every integer. Moreover some connected graph of order $n$ has a nonsingular adjacency matrix with an inverse diagonal entry of absolute value at least $B_n$.

The usual binary Hadamard upper bounds for both determinants and inverse entries have logarithm $\tfrac12 n\log n-n+O(\log n)$. The interval is therefore sharp through the linear term in its logarithm. This gives a partial answer to Abdollahi [1, Question 2.4 and final Problems 1 and 3], not a classification of the remaining fringe of possible values. It does not identify exact finite-order maxima or minima.

**Spectral corollary.** Write $\eta(n)$ for the smallest *absolute value* of a nonzero adjacency eigenvalue among connected graphs on $n$ vertices. Singular graphs are allowed. Then
$$
\log\eta(n)=-\tfrac12n\log n+n+O(n^{0.82}\log n).
$$

## Prior work and scope

The necessary congruences are classical: see [Abdollahi, Proposition 2.3(3)](https://arxiv.org/pdf/0908.3324#page=2) in odd order and [Auel, Biesel and Voight, Proposition 3.20](https://math.dartmouth.edu/~auel/papers/docs/ABV_stickelberger.pdf#page=10) for symmetric integer matrices with even diagonal in order divisible by four. Adjoining one isolated edge to an order $2\bmod 4$ graph negates its determinant and reduces that case to theirs. Section 1 includes a short proof for adjacency matrices.

[Graham and Sloane, Theorem 3](https://mathweb.ucsd.edu/~ronspubs/84_03_anti_hadamard.pdf#page=4) treat symmetric binary matrices in the anti-Hadamard problem and [§VIII(1)](https://mathweb.ucsd.edu/~ronspubs/84_03_anti_hadamard.pdf#page=22) asks for improved bounds. [Alon and Vũ](https://web.math.princeton.edu/~nalon/PDFS/av1.pdf#page=4) give large inverse entries of unrestricted binary matrices, and [Shitov, Theorem 1](https://www.researchgate.net/publication/397595060_The_range_of_0-1_determinants_is_large) gives long intervals of unrestricted binary determinants. The [companion proof](../r210-anti-hadamard-all-orders/PROOF.md) sharpens those unrestricted estimates at every order. We reuse its Walsh cycle and conference matrix, not its numerical lower bound.

The graph constraint changes the construction. For example, the bipartite double with off-diagonal blocks $M,M^\top$ (compare [Severini, Proposition 5](https://arxiv.org/pdf/quant-ph/0511147#page=3)) gives only signed squares. For $M$ binary of order $n/2$ the magnitude of that determinant has logarithm at most $\tfrac12 n\log n-\tfrac32 n+O(\log n)$. Here we use a signed matrix with oriented support, realize it by pairs of vertices, and correct a quadratic offset with the remaining edges. This obtains the linear coefficient $-1$ for the admissible graph interval and inverse entries together. The spectral statement is a consequence.

## 1. Necessary congruences

In odd order, reduction modulo two gives an alternating matrix of odd order. In even order $n=2k$, let $A$ be the adjacency matrix and let $A^-$ be formed by negating the entries below the diagonal. Then
$$
\det A\equiv(-1)^k\det A^-\pmod4 .
$$
Indeed, in either expansion permutations with fixed points contribute zero. Terms with two or more cycles of length at least three, grouped by the two orientations of each such cycle, give zero modulo four: odd cycles cancel in the skew case, and otherwise there are at least four equal terms. A single such cycle must be even, and its two orientations give equal terms, whose overall sign does not matter modulo four. Terms consisting of $k$ transpositions change by $(-1)^k$. Since the skew determinant is a square of an integer Pfaffian, (1) follows.

## 2. A signed system with oriented support

The ingredients are specified here so that the graph proof can be read independently. Take a power of two $d\ge2$, set $b=2d+4$, take $s=4^r\ge4$, and let $p$ be an odd prime with $t=p+1$. Put
$$
a=bdt,\qquad k=as,\qquad N=2k .
$$

### 2.1. The color matrix

On the $b$ layers indexed by $\mathbb Z/b\mathbb Z$ use the $d$-regular circulant with differences $\pm1,\ldots,\pm d/2$. At each layer assign its incident edges bijectively to the $d$ rows of a Sylvester Hadamard matrix of order $d$. Write $v_{i,e}$ for the assigned row viewed as a column. Define a symmetric $bd$ by $bd$ matrix $W$ by placing
$$
W_{ij}=v_{i,e}v_{j,e}^{\top}\quad(e=ij)
$$
in the blocks of adjacent layers, with other blocks zero. Then $W^2=d^2 I$: an off-diagonal two-step term vanishes by orthogonality at the intermediate layer, and a diagonal block is $d\sum_{e\ni i}v_{i,e}v_{i,e}^{\top}=d^2 I$.

Let $C$ be the Paley conference matrix on $\mathbb F_p\cup\{\infty\}$: the finite block is $(\lambda(i-j))$, for quadratic character $\lambda$ with $\lambda(0)=0$; the infinite row has ones off the diagonal and the infinite column has $\sigma=\lambda(-1)$ off the diagonal, with diagonal zero. For distinct finite rows $i,j$ the finite part of their inner product is $-1$: as $h$ runs over the field except $j$, $(i-h)/(j-h)$ runs over all values except $1$. The extra column contributes $1$, and each finite row is orthogonal to the infinite one. Thus $CC^\top=pI$, and $C^\top=\sigma C$. Put
$$
K=W\otimes C,\qquad
KK^\top=d^2p I,\qquad K^2=\sigma d^2p I.
$$
Number the $a$ colors (layer, Hadamard slot, Paley index) in any fixed order.

### 2.2. The Walsh cycle

On $V=\mathbb F_2^{2r}$ let $Q_{iv}=(-1)^{i\cdot v}$ and let $\pi$ be multiplication by a generator of $\mathbb F_s^\times$ in binary coordinates. Put $Pe_i=e_{\pi(i)}$ and $\epsilon_{(u,v)}=(-1)^{u\cdot v}$ for the splitting into two $r$-bit halves. The matrix
$$
H=s^{-1/2} QP\operatorname{diag}(\epsilon)Q
$$
has entries $\pm1$ since $\sum_{u,v}(-1)^{u\cdot v+c\cdot u+f\cdot v}=\sqrt{s}(-1)^{c\cdot f}$. Also $QH=\sqrt{s}P\operatorname{diag}(\epsilon)Q$. Write $i_1,\ldots,i_L$, $L=s-1$, for the nonzero cycle, abbreviate $\epsilon_{i_j}$ to $\epsilon_j$, and let $q_v=Q_{i_1v}$.

### 2.3. Powers and unit minor

Use input $w$, main variables $x_{jv}$ for $1\le j\le a$, $v\in V$, and helpers. Write $Y_{\ell,j}=\sum_v Q_{i_\ell v}x_{jv}$. The row indexed by $(j,0)$ is $\sum_v x_{jv}=0$. Define helper coordinates
$$
u_j=2\sqrt s\,\sigma d^2p\,\epsilon_{L-1}\epsilon_{L-2}
\sum_{v:Q_{i_{L-2}v}=1}x_{jv},\quad 1\le j\le a.
$$
Let $J$ be the lower shift on $a$ coordinates. For $v\ne0$ take the main rows
$$
\big((I-K\otimes H)x\big)_{jv}
-q_v(e_1w+Ju-\epsilon_L K u)_j=0. \tag{2}
$$

The main-to-main coefficients lie in $\{0,1,-1\}$, since $K$ has zero diagonal. Each helper can be defined with binary rows: a new variable plus a sum of distinct existing variables equals zero, giving a negative sum; a second negation gives a positive sum or a fresh copy. Binary doubling and addition implement the multiplier in $O(\log N)$ rows per color. Use two positive copies of $w$ and each $u_j$ when necessary so that coefficients in (2) involving these helpers are all $0,\pm1$. All helper equations are binary and have unit pivots on the newly defined coordinates. There are $O(a\log N)$ of them.

For the determinant calculation, delete the input column, i.e. put $w=0$. Eliminate the unit triangular helper block. On the subspace of sum zero in each color the full expression on the left of (2) has color sums zero, since $H$ preserves that subspace and $\sum_v q_v=0$. Replacing the zero-position coordinate in each input color by its sum is a determinant-one change of variables, so expanding the sum rows leaves the determinant of the restricted map, in the same nonzero-position coordinates on both sides. Conjugate it to the nonconstant Walsh coordinates.

With $w$ restored, these equations are
$$
Y_1-\sqrt{s}\epsilon_L K Y_L=s(e_1w+Ju-\epsilon_L K u),\qquad
Y_i=\sqrt{s}\epsilon_{i-1} K Y_{i-1}\quad(2\le i\le L).
$$
The last $L-1$ block rows have unit lower triangular block on their own coordinates. They give
$$
Y_L=R Y_1,\qquad
R=(\sigma s d^2 p)^{(s-2)/2}\prod_{i=1}^{L-1}\epsilon_i .
$$
Their last two steps also give $Y_L=\sigma s d^2p\,\epsilon_{L-1}\epsilon_{L-2}Y_{L-2}$. Since each color sum is zero, the sum on the positive half of the character is $Y_{L-2,j}/2$. Thus $u=Y_L/\sqrt{s}$, cancelling the last-to-first terms. The first equation reduces to $Y_1=s(e_1w+Ju)$, or $u=z(e_1w+Ju)$ for $z=\sqrt s R$. The remaining Schur complement is $I-zJ$, of determinant one. Thus deleting the input column gives a unit minor, and the kernel with $w=1$ has
$$
u_0=w=1,\quad u_j=z^j\quad(1\le j\le a). \tag{3}
$$

**Orienting the support.** Now permute just the main rows by shifting their layer indices by $d/2+1$ modulo $b$, leaving the columns in place. Each nonzero main-to-main entry has row layer minus column layer in $\{1,\ldots,d+1\}$ modulo $b$. This holds also for the sum rows and the identity entries. Since $b=2d+4$, the main square block has zero diagonal and never has nonzero entries in both positions $(i,j),(j,i)$. The minor still has absolute value one.

## 3. Symmetric realization by pairs

For odd $n=2m+1$ let $U$ be the rectangular system just constructed, padded to $m$ rows and $m+1$ columns. Before padding, append private helper coordinates of values
$$
\pm 2^e w,\qquad \pm 2^e u_a
\quad(0\le e\le\lceil\log |z|\rceil)
$$
using binary unit-pivot rows, with all listed coordinates distinct from the $u_j$'s and from one another. Padding uses one fresh variable set to zero per row. For even $n=2m+2$ first pad the one-input system to $m-1$ rows, then add a second free input $f$ and one variable $g$ with binary row $f+g=0$. In each case $U$ has $m$ rows and a unit minor after deleting its free input columns. The size check is in §5.

Construct an adjacency matrix congruent over the integers to
$$
\begin{pmatrix}0&U\\ U^\top&B\end{pmatrix}. \tag{4}
$$
Pair each main row with the main column of the same index, using two physical vertices per pair. For a pair replace its two physical unit vectors by the row basis vector $(1,-1)$ and the column basis vector $(1,0)$. This change has determinant one. All other rows and columns correspond to separate unpaired vertices.

* For a nonzero main entry $U_{ij}$ between two pairs, put ones in both positions of the first physical row of the $2\times2$ adjacency block from $i$ to $j$ if the sign is positive, and in both positions of its second row if negative. Other entries of this block are zero; use its transpose in the reverse direction. This gives the prescribed row-to-column coefficient, zero in the reverse row-to-column position, and zero between the two row vectors. The support orientation avoids conflicts.
* For a main row and an unpaired column, join just the first or just the second vertex of the pair to the column according to the sign of a nonzero entry. For an unpaired row and a main column, join the row to both vertices of that pair for a one. This produces no row-to-row interaction.
* Realize the binary entries between unpaired rows and columns by ordinary edges. Put no other edges at first.

This yields (4) with some fixed bottom block $B_0$ of zero diagonal and $0,1$ entries. Its nonzeros involve only pairs of main columns or main columns and the signed-row helper inputs from (2). In particular there are no edges yet between unpaired columns. We will use those freely.

Let $E$ have as columns the kernel vectors of $U$ obtained by assigning a unit vector to the free inputs. Since the minor is a unit, there is a unimodular column basis change taking $U$ to $[I_m\ \ 0]$ with last columns $E$ (use the inverse minor for the other columns). Congruence on (4) then gives
$$
\det A=(-1)^m\det(E^\top B E). \tag{5}
$$
Indeed the first $2m$ coordinates have block $\left(\begin{smallmatrix}0&I\\I&*\end{smallmatrix}\right)$ of determinant $(-1)^m$ with zero lower-right inverse block, leaving exactly $E^\top B E$ as Schur complement. When nonsingular, the inverse on the original column block of (4) is
$$
E(E^\top B E)^{-1}E^\top. \tag{6}
$$
The inverse entries at unpaired column vertices are unchanged by undoing the physical pair transformations.

## 4. Correcting the offset and reading the digits

Let $c$ denote the first kernel vector and $Z=|z|^a$. We bound the fixed even offset $F=c^\top B_0c$. With input one, the largest norm of a mode $Y_i$ occurs at $Y_L$ since each step scales Euclidean norm by $\sqrt{sp}\,d$. Thus $|x_{jv}|\le\|Y_L\|_2=\sqrt{s}\|u\|_2\le\sqrt{k}Z$ by Walsh inversion. The copies of the input and the $u_j$'s used in (2) have magnitude at most $Z$. Consequently $|F|\le n^3 Z^2$. No large private power-of-two coordinate enters $F$.

For any signed integer $h$ with $|h|<|z|^{2a+1}$ we can change $c^\top Bc$ to $F+2h$. Write $h$ in signed base $z$ with $2a+1$ digits of absolute value below $|z|$. For positions $j=0,\ldots,a-1$ join the vertex $u_j$ to the private signed binary multiples of $w$ selected by that digit. For positions $a+j$, $0\le j\le a$, use $u_j$ and the private multiples of $u_a$ instead. By (3) the two lists of distinct edges add precisely the required doubled products.

For odd order, (5) now reads $\det A=(-1)^m(F+2h)$. For even order join $f$ and $g$ and optionally join $f$ to $w$, with indicator $\delta\in\{0,1\}$. As the second kernel vector has entries $1,-1$ at $f,g$ and is zero elsewhere, the small matrix in (5) is
$$
\begin{pmatrix}F+2h&\delta\\ \delta&-2\end{pmatrix}.
$$
This realizes determinants $(-1)^m[-2(F+2h)-\delta^2]$. Since $F$ is even and $n/2=m+1$, the two residues are $0$ and $(-1)^{n/2}$ modulo four. Varying $h$ by one changes the even-order determinant by four in absolute step size, and the odd-order determinant by two. For target absolute value at most $Z^2$, the required $|h|$ is at most $(n^3+2)Z^2$, within the digit range because $|z|>n^3+2$ for the parameters below.

For unrestricted symmetric binary matrices, a diagonal one at $w$ can adjust the parity of $F+2h$. In even order use $\delta=0$ and put a diagonal one at $f$ too, making the bottom diagonal of the small matrix $-1$. This gives the unrestricted interval.

For the graph inverse claim use $F+2h=2$ in odd order, and $F+2h=0,\ \delta=1$ in even order. Equation (6) at the unpaired vertex $u_a$ gives inverse diagonal entry $Z^2/2$ or $2Z^2$, respectively.

For any nonsingular disconnected realization, keep a component with the desired inverse entry if relevant. Join it to a second component by connecting one vertex of the first to the open neighborhood of any vertex $j$ of the second. If the second component has matrix $D$, the vector $De_j$ satisfies $(De_j)^\top D^{-1}(De_j)=0$. Taking its Schur complement shows that the determinant is unchanged, as is the inverse block on the first component. Repeat to obtain a connected graph. For zero determinant one may simply take a star.

## 5. Size and the second-order term

Take powers of two $d$ and four $s$ respectively in $(n^{1/5}/2,n^{1/5}]$ and $(n^{1/5}/4,n^{1/5}]$. Put $X=(n-n^{0.82})/(2bds)-1\asymp n^{2/5}$. Choose a prime $p\in[X-X^{0.525},X]$ by Baker–Harman–Pintz [3]. Then
$$
n^{0.82}\le n-N\le n^{0.82}+2bdsX^{0.525}=O(n^{0.82}),
$$
as $3/5+(2/5)0.525=0.81$. The additional vertices on both sides of the rectangular system together number $O(a\log N+\log |z|)=O(n^{4/5}\log n)=o(n^{0.82})$; this leaves room for the stated padding. Also $\log |z|=\Theta(s\log n)$.

Finally,
$$
\begin{aligned}
\log Z^2
 &= a\log s+a(s-2)\log(s d^2p),\\
s d^2p
 &= \frac{N}{4}\cdot\frac{2d}{2d+4}\cdot\frac{p}{p+1}.
\end{aligned}
$$
Hence $\log Z^2=\tfrac12N\log N-N+O(a\log N+N/d+N/p)$, which is $\tfrac12 n\log n-n+O(n^{0.82}\log n)$. This absorbs the constant factor in the inverse bound as well. $\square$

## 6. Upper bounds and spectral corollary

For any binary matrix $T$ of order $j$, bordering $\mathbf{1}\mathbf{1}^\top-2T$ by an initial row and column of ones gives a sign matrix of determinant $(-2)^j\det T$. Hadamard's inequality gives
$$
|\det T|\le D_j:=2^{-j}(j+1)^{(j+1)/2}.
$$
For a nonsingular binary matrix of order $n$, Cramer's rule bounds the absolute inverse entries by $D_{n-1}$. This proves the upper estimates in the introduction. For a nonsingular adjacency matrix, the reciprocal of its smallest absolute eigenvalue is its inverse operator norm, which is at least the absolute value of any inverse diagonal entry. The inverse witness of §4 therefore gives $\eta(n)\le B_n^{-1}$.

For the reverse inequality, the coefficient of $x^{n-j}$ in $\det(xI-A)$ is, up to sign, the sum of the order-$j$ principal minors. The sum of all absolute coefficients is at most
$$
\begin{aligned}
\sum_{j=0}^n\binom nj D_j
 &\le \sqrt{n+1}\left(1+\frac{\sqrt{n+1}}2\right)^n\\
 &= 2^{\frac12n\log n-n+O(\sqrt n)}.
\end{aligned}
$$
Divide the characteristic polynomial by the largest power of $x$ that divides it. Its remaining constant term has absolute value at least one, and all nonzero roots persist. At any such root of modulus at most one, the remaining nonconstant terms have total absolute value bounded by the modulus times the displayed coefficient bound. This proves the claimed lower bound, including for singular graphs. $\square$

## Reproducibility

[Exact finite checks](checks/REPLAY.md) construct the physical graphs and verify sample determinants and inverse diagonals. These checks are not used in the proof.

## References

1. A. Abdollahi, [*Determinants of adjacency matrices of graphs*](https://arxiv.org/pdf/0908.3324), arXiv:0908.3324 (2009).
2. [*Anti-Hadamard matrices and consecutive binary determinants at every order*](../r210-anti-hadamard-all-orders/PROOF.md), companion manuscript, §§1–3.
3. R. C. Baker, G. Harman and J. Pintz, [*The difference between consecutive primes, II*](https://doi.org/10.1112/plms/83.3.532), Proceedings of the London Mathematical Society **83** (2001), 532–562, Theorem 1.
