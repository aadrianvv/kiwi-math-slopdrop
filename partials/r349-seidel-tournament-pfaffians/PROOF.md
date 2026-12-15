# An initial interval for absolute Pfaffians of tournaments

> **Research draft.** Not independently reviewed. No claim of priority or formal verification.

A Seidel tournament matrix is skew-symmetric, with all off-diagonal entries in $\{-1,1\}$. For even $n$ write $D(n)$ for the set of absolute Pfaffians of these matrices of order $n$, equivalently the set of square roots of their determinants. Define $g(n)$ to be the **least positive odd integer missing from $D(n)$**, allowing it to lie above the maximum. All logarithms are to base two.

**Theorem.** For all sufficiently large even $n$ every positive odd number up to
$$
2^{\frac14 n\log n-O(n^{0.82}\log n)}
$$
belongs to $D(n)$. In particular
$$
\log g(n)=\tfrac14 n\log n+O(n^{0.82}\log n).
$$
The same logarithmic estimate holds for the maximum absolute inverse entry among Seidel tournament matrices of determinant one.

Indeed each Pfaffian is odd by its expansion into $(n-1)!!$ signed terms, and Hadamard gives an absolute upper bound $(n-1)^{n/4}$. At determinant one, the entries of the inverse are, up to sign, Pfaffians of principal submatrices of order $n-2$ by Pfaffian cofactor expansion. These give the requisite upper bounds.

Klanderman, Montee, Piotrowski, Rice and Shader [1, §3] give a quadratic initial interval and ask about the first gap in Motivating Question (d). This is an asymptotic result about the first missing odd integer. Whenever an internal gap exists, that integer is its first element. We do **not** prove their Conjecture 6.3 that an internal gap always exists for even $n\ge8$, or classify the entire set in Question (e).

## 1. Paired vertices and two free vertices

Consider a system of $m$ linear equations in $m$ variables with an extra input $w$,
$$
U X+\rho w=0,\qquad
\det U=1,\quad U_{ii}=1,\quad
U_{ij}\in\{0,2,-2\}\ (i\ne j),\quad
U_{ij}U_{ji}=0\ (i\ne j),\quad \rho_i\in\{0,2,-2\}.
\tag{1}
$$
Put $c=-U^{-1}\rho$. For any signs $s_0,s_1,\ldots,s_m$ there is a Seidel tournament matrix of order $2m+2$ with absolute Pfaffian
$$
\left|s_0+\sum_{i=1}^m s_i c_i\right| . \tag{2}
$$

To see this, give each index a pair of vertices, with two more vertices $f,g$. In each pair put the internal upper entry $+1$ and use the new basis vectors $r_i=(1,-1)$, $v_i=(1,0)$. Their skew pairing is one. When $U_{ij}=2e\ne0$ for $i\ne j$, use the block
$$
\begin{pmatrix}e&e\\-e&-e\end{pmatrix}
$$
from pair $i$ to pair $j$, with negative transpose in reverse. This gives pairing $2e$ from $r_i$ to $v_j$, zero from $r_j$ to $v_i$, and zero between $r_i,r_j$. When both directions are zero, use a constant sign block with negative transpose in reverse. Give the two entries from pair $i$ to $f$ any signs of difference $\rho_i$, and to $g$ both sign $s_i$. Set the $f,g$ entry to $s_0$.

After this unimodular basis change and ordering the $r$'s first the matrix is
$$
\begin{pmatrix}0&V\\-V^\top&B_0\end{pmatrix},
\qquad V=[\,U\ \rho\ 0\,].
$$
Change the lower basis to the first $m$ columns of $\binom{U^{-1}}{0}$ (two bottom zero rows) followed by the two columns of
$$
E=\begin{pmatrix}c&0\\1&0\\0&1\end{pmatrix}.
$$
This gives $V=[\,I\ 0\,]$. The first $2m$ coordinates form a block $\left(\begin{smallmatrix}0&I\\-I&*\end{smallmatrix}\right)$ of determinant one with zero lower-right inverse block. Its Schur complement is exactly $E^\top B_0 E$, whose upper off-diagonal entry is the expression inside (2). This proves (2). When that expression equals one, the inverse on the lower block before the second basis change is $E(E^\top B_0 E)^{-1}E^\top$. Hence in the original matrix the sum of the two inverse entries from pair $i$ to $g$ has absolute value $|c_i|$, since summing their rows kills $r_i$ and retains $v_i$.

## 2. A directed color matrix

We adapt the signed system of [2]. Here the identity must remain on the diagonal, so simply permuting its rows to orient the support is not available.

Take a power of two $d\ge2$ and set $b=2d+4$. Index layers by $\mathbb Z/b\mathbb Z$. Let $\mathcal D=\{\pm1,\ldots,\pm d/2\}$, and assign the $d$ rows of a Sylvester sign matrix of order $d$ bijectively to the differences $h\in\mathcal D$, writing $v_h$ for the assigned row as a column. Define the symmetric $bd$ by $bd$ matrix $W$ by the blocks
$$
W_{i,i+h}=v_h v_{-h}^\top\quad(h\in\mathcal D)
$$
and zero otherwise. Then $W^2=d^2 I$ by orthogonality at the intermediate layer. It commutes with the permutation shifting the layers by $d/2+1$ since the assignment depends only on the differences.

Let $p$ be an odd prime, $t=p+1$, $\sigma=(-1)^{(p-1)/2}$ and $C$ the Paley conference matrix of order $t$ with $C^2=\sigma p I$ as in [2, §2.1]. Explicitly the finite block is $(\lambda(i-j))$ for the quadratic character modulo $p$, the additional row and column have off-diagonal entries $1,\sigma$ respectively, and the diagonal is zero. On $a=bdt$ colors let $P$ shift just the layer by $d/2+1$. Put
$$
K=P(W\otimes C).
$$
It follows that
$$
K^2=\sigma d^2p\,P^2,\qquad K_{ij}\in\{0,\pm1\}.
$$
Every nonzero entry has row minus column layer in $\{1,\ldots,d+1\}$ modulo $b$, so no diagonal or two-way pair occurs.

## 3. Generating powers with even coefficients

Take $s=4^r\ge4$, $L=s-1$. Recall the Walsh shift from [3, §1]. On $V=\mathbb F_2^{2r}$ put $Q_{iv}=(-1)^{i\cdot v}$, take a linear map $\pi$ cycling all nonzero indices (multiplication by a field generator), and let $\Pi e_i=e_{\pi(i)}$. For $i=(u,v)$ in $r$-bit halves put $\epsilon_i=(-1)^{u\cdot v}$. Then
$$
H=s^{-1/2} Q\Pi\operatorname{diag}(\epsilon)Q
$$
has sign entries by the bent Walsh identity; summing over one half of the frequencies leaves exactly one value of the other half. We have $QH=\sqrt s\,\Pi\operatorname{diag}(\epsilon)Q$. Order the nonzero indices $i_1,\ldots,i_L$ cyclically, write $\epsilon_j=\epsilon_{i_j}$ in cycle subscripts and set $q_v=Q_{i_1v}$.

Use main variables $x_{jv}$ in $a$ colors of $s$ slots, input $w$, and helper coordinates. Write $S_j=\sum_v x_{jv}$ and $Y_{\ell,j}=\sum_v Q_{i_\ell v}x_{jv}$ for the Walsh sums. Define helpers
$$
\tau=2S,\qquad u=4\sqrt s\,\sigma d^2p\,\epsilon_{L-1}\epsilon_{L-2}P^2Y_{L-2}.
\tag{3}
$$
Unlike in [2], use the **full signed sum** defining $Y_{L-2}$, so (3) is valid even before imposing $S=0$. Let $J$ be the lower shift on the $a$ colors in any fixed enumeration and $F=P^{L-1}$. In **every** main slot, including $v=0$, use the equation
$$
\big((I-2K\otimes H)x\big)_{jv}
+\mathbf1_{v=0}\sqrt s\,(K\tau)_j
-2q_v\left(F^{-1}(e_1w+Ju)-\epsilon_L K u\right)_j=0.
\tag{4}
$$
The correction at zero eliminates the constant frequency without removing any diagonal ones.

### Implementation

A new helper may be defined as twice a signed sum of distinct existing variables or of the input, using a row with unit diagonal and all other entries $0,\pm2$. Signals $2^h y$ for $h\ge1$ cost one step per doubling. Every multiple $M y$ with **even** integer $M$ can be made with $O(1+\log(1+|M|))$ steps by a final twice-sum selecting bits of $M/2$. For $u$, first form $2Y_{L-2}$ and apply this rule to its even multiplier in (3). Make two distinct copies of each final $u_j$ by repeating its defining row with a new pivot, so the two terms in (4) can use separate copies. No $u_j$ defining row uses a main variable directly.

Use $\tau=2S$ directly. To realize $\sqrt s\,\tau_j$ in (4), use the signal $(\sqrt s/2)\tau_j$, obtained by doubling or by $\tau_j$ itself if $s=4$. Since $K$ has zero diagonal, a row of color $j$ never uses its own $\tau_j$; thus even the direct case has no two-way pair. Helper rows have no two-way pairs among themselves as definitions use only earlier helpers. The main square part is oriented by $K$, and the input occurs with coefficient of magnitude at most two. Consequently the required entry and support conditions in (1) hold with $as+O(a\log(as))$ variables.

### Unit determinant and solution

Eliminate the helper equations by their unit triangular block. Conjugate the main system by the Walsh transform. In the zero mode (4) reads
$$
S-2\sqrt s\,K S+\sqrt s\,K\tau=S=0 .
$$
For the remaining modes put $D=2\sqrt s$. We obtain
$$
Y_1-D\epsilon_L K Y_L=2s(F^{-1}(e_1w+Ju)-\epsilon_L K u),
\qquad
Y_i=D\epsilon_{i-1}K Y_{i-1}\quad(2\le i\le L).
$$
Here the extra zero-slot term has vanished because $S=0$. The last $L-1$ block rows have unit lower triangular block on their own variables. They give
$$
Y_L=R F Y_1,\qquad
R=(4\sigma s d^2 p)^{(s-2)/2}\prod_{i=1}^{L-1}\epsilon_i .
$$
Their last two steps also give $Y_L=4\sigma s d^2p\,\epsilon_{L-1}\epsilon_{L-2}P^2Y_{L-2}$, so (3) says $u=Y_L/\sqrt s$, precisely cancelling the closing terms. With $z=2\sqrt s R$, the remaining Schur complement on $Y_1$ is $I-z F^{-1} JF$, of determinant one. This proves $\det U=1$. The restored input gives $u=z(e_1w+Ju)$, hence at $w=1$
$$
u_0=w=1,\qquad u_j=z^j\quad(1\le j\le a).
$$

## 4. Free signs and padding

For $0\le h<|z|^a$, write $h=\sum_{j=0}^{a-1}d_j z^j$ with signed digits $|d_j|<|z|$. Append helpers with final output $2h$ at input one: start an accumulator at zero and, from the highest bit of the digit magnitudes to the lowest, define the next accumulator as twice the previous one plus twice the signed subset sum of the selected $u_j$'s (including the input for $j=0$). This uses $O(\log |z|)$ rows and preserves (1).

Now give every helper **except the final output** a fresh duplicate by repeating its defining equation with a new pivot. These additional copies occur in no other equations and preserve (1). In (2) give opposite signs to each helper and its duplicate. Give positive signs to all main coordinates, which sum to zero. The remaining choices $s_0=1$ and output sign $+1$ yield $1+2h$. Additional variables set to zero with unit pivot permit padding to any larger even order. For $h=0$ the determinant is one, with a pair of inverse entries whose sum has magnitude $|z|^a$ by §1 applied to $u_a$.

## 5. All even orders

As in [2, §5], choose a power of two $d\asymp n^{1/5}$, a power of four $s\asymp n^{1/5}$, and let
$$
X=(n-n^{0.82})/(2bds)-1\asymp n^{2/5}.
$$
Take a prime $p\in[X-X^{0.525},X]$ by Baker–Harman–Pintz [4]. The main order $N=2as$ satisfies $n^{0.82}\le n-N=O(n^{0.82})$ since $2bds X^{0.525}=O(n^{0.81})$. Extra vertices cost $O(a\log n+\log |z|)=O(n^{4/5}\log n)=o(n^{0.82})$, including the two unpaired vertices. Finally
$$
\log |z|^a=a\log(2\sqrt s)+\tfrac a2(s-2)\log(4s d^2 p),\qquad
4s d^2p=N\cdot\frac{2d}{2d+4}\cdot\frac{p}{p+1}.
$$
Thus $\log |z|^a=\tfrac14 n\log n+O(n^{0.82}\log n)$, which proves all assertions. $\square$

## Replay

Run `python3 -I -B verify-tournament-pfaffian.py` to check two concrete tournaments of order 2604, the exact determinant-one reduced system, and all 64 generated powers. The replay verifies the displayed reduction on these examples; it is not an independent full-size Pfaffian calculation and is not used to prove the asymptotic theorem.

## References

1. S. Klanderman, M. Montee, A. Piotrowski, A. Rice and B. Shader, [*Determinants of Seidel tournament matrices*](https://doi.org/10.1016/j.laa.2024.11.011), Linear Algebra and its Applications (2025). [Preprint, Motivating Questions](https://arxiv.org/pdf/2406.09697#page=3), [Conjecture 6.3](https://arxiv.org/pdf/2406.09697#page=16).
2. [*Adjacency determinants at the binary Hadamard scale*](../../results/algebra-and-coding/r231-connected-graph-determinant-and-small-eigenvalues/PROOF.md), companion manuscript, §§2 and 5.
3. [*Anti-Hadamard matrices and consecutive binary determinants at every order*](../../results/algebra-and-coding/r210-anti-hadamard-all-orders/PROOF.md), companion manuscript, §1.
4. R. C. Baker, G. Harman and J. Pintz, [*The difference between consecutive primes, II*](https://doi.org/10.1112/plms/83.3.532), Proceedings of the London Mathematical Society **83** (2001), 532–562, Theorem 1.
