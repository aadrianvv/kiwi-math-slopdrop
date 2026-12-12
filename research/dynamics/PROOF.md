# Shifting a stack under piecewise-linear and birational rowmotion

**Research draft.** This addresses [Adenbaum, Barnard, Ceballos, Chenevière, Defant, Hopkins, Müller, Rubey and Striker, §6.5, Conjecture 6.8](https://arxiv.org/abs/2609.12983). In particular it addresses the earlier finite-order question of Williams reported there.

## Result and scope

For any two alt $\nu$-Tamari lattices for the same path, there is an integral piecewise-linear homeomorphism of their clique polytopes that intertwines rowmotion. It restricts to a bijection on each denominator grid. Write $T,T'$ for the two actions, $\Phi$ for this map, and $s$ for sum of coordinates. There is a continuous piecewise-linear function $f$ such that

$$
 s(\Phi x)-s(x)=f(Tx)-f(x).
$$

Thus every pair of matched orbits has identical upper and lower time averages, respectively. Their averages over $N$ steps differ by $O(1/N)$ uniformly in the initial point. This proves equality of ordinary limits whenever either exists, in particular on **all rational points** and **Lebesgue-almost every real point**. If the limit notation in Conjecture 6.8 is read as additionally asserting convergence at every irrational point for arbitrary paths, that separate assertion remains open here.

The [exact order calculation](order.md) treats staircase stacks. For the classical Tamari lattice this proves **finite order on the whole real polytope**, by conjugacy to the Stanley lattice and the known finite order there (see the discussion following Conjecture 6.8). Thus in this case the ordinary averages exist at every point. The proof also gives a positive birational conjugacy for the maximal-clique lift specified below.

The discrete invariance theorem is already in [Adenbaum et al., Theorem 1.1](https://arxiv.org/abs/2609.12983). [He, *Weighted rowmotion is invariant under cross Tamari rearrangement*](https://doi.org/10.5281/zenodo.24807414) proves the more general **discrete** moon result by retiming exterior data. Here we use the elementary stack move of Adenbaum et al. and related retiming, but work with path sums and a triangular matrix identity. [Johnson and Liu](https://arxiv.org/abs/2210.04326) give chain shifting and promotion for rectangles and moon shapes. The extra issue here is conjugating a sweep in the presence of arbitrary constraints from the part of the stack that moves. The proof below derives the required path identities directly.

## 1. Boxes, cliques and one move

Use row and column indices increasing **down** and **left**, respectively, from the top right of a stack. Rows are nested intervals, decreasing by inclusion. Omit empty rows and columns. Two boxes conflict if comparable in coordinate order and their bounding rectangle belongs to the stack. This includes pairs in one row or column. This is the undirected Galois graph by [Müller, Definition 2.1 and Theorem 1.1](https://arxiv.org/abs/2605.13770) with the box labels identified as in Adenbaum et al., Theorem 3.4. Use the sweep in increasing coordinate order. The maximal chain in the proof of their Lemma 3.6 reads in reverse sweep order, so this gives the specified action or its inverse according to convention. Conjugacy for either gives it for both, and reversing time preserves the coboundary conclusion. Incomparable boxes have commuting toggles.

The clique polytope consists of nonnegative labels with sum at most $1$ on every clique. A toggle replaces a label by $1$ minus the largest **inclusive** sum on a maximal clique through that box. On positive variables, for a common positive parameter $H$, use the birational toggle

$$
 X_v \longleftarrow H\left(\sum_{C\ni v}\prod_{p\in C}X_p\right)^{-1}
$$

over maximal cliques. Both are involutions. The PL formula follows from the positive formula by taking $H=t$, $X_v=t^{x_v}$ and limiting logarithms to base $t$ as $t\to\infty$. We tropicalize only identities between subtraction-free expressions, even though we will use subtraction in proving them.

A maximal clique is a saturated path in a rectangle consisting of rows $1,\ldots,r$ and the whole column interval of row $r$, from its least to its greatest corner. Here $r$ ends a run of equal rows. Indeed, the first and last boxes of a clique span a full rectangle. Maximality forces the path to fill all steps, reach both ends of the interval of its last row, start in row one and reach the end of the run. Conversely a path meeting these requirements cannot be enlarged.

Take a Ferrers part $P$ of the first $m$ rows, each starting in column one and of weakly decreasing lengths with last length $n$. The remaining stack $V$ lies in columns $1,\ldots,n-1$. Translate $V$ one unit toward larger column indices, leaving $P$ fixed. These moves and their inverses suffice. Indeed, to align a stack at column one, take the first row not starting at one and shift that row and all later rows back one column. The earlier rows form $P$ and the shifted rows now lie in columns $1,\ldots,n-1$. Repeat. All stacks of a fixed path have the same row lengths by Adenbaum et al., §3.2.

For any maximal clique meeting $V$, fix its portion in $V$. If its first box there is in column $b$ and its last row starts at $a$, the possible portions in $P$ are precisely *all* increasing unit-step paths from $(1,a)$ to $(m,b)$. This follows from the preceding description. The translation changes the endpoints to $a+1,b+1$ and transports the chosen portion of $V$ unchanged. The maximal cliques confined to $P$ are its own maximal paths, unchanged in both shapes since row $m+1$ is strictly shorter than row $m$.

Consequently, during the sweep on $P$ with $V$ frozen, we have its ordinary paths together with a finite list $D$ of extra intervals $[a,b]\subseteq[1,n-1]$. Each adds the indicated family of paths weighted by a positive coefficient $c$, the product on the fixed portion in $V$. Allow repetitions. Let $D^+$ shift each interval right in index by one, keeping its coefficient.

Write $R$ for the ordinary birational sweep on $P$ alone and $Q_D$ for its sweep with these extra weighted paths. Write $L_{ab}(x)$ for the sum of path products in $P$ from $(1,a)$ to $(m,b)$. The identities we need are

$$
 L_{a+1,b+1}(R x)=L_{ab}(x),\qquad
 Q_{D^+}R=R Q_D,\qquad
 \prod_j (Q_D x)_{ij}=\prod_j (R x)_{ij}\quad(1\le i\le m).
 \tag{1}
$$

They hold for arbitrary positive coefficients. We prove them before assembling the conjugacy.

## 2. A transfer identity for the ordinary sweep

For a labeling $x$ of $P$ let $A(x)$ be the sum of path products from $(1,1)$ to each box and $B(x)$ the sum from each box to any maximal corner. Both include the box. If $y=R x$, then

$$
 F=A(y)=H/B(x)
 \tag{2}
$$

entrywise. Indeed when a box is visited, all earlier labels along a path have changed and all later labels are old. The toggle equation says exactly $A(y)_v B(x)_v=H$, multiplying the new label by the inclusive old clique sum at that visit.

For each full column $j\le n$, use column vectors indexed by $1,\ldots,m$. Put $S_{i+1,i}=1$ with other entries zero, and

$$
 K_j(x)=\operatorname{diag}(1/x_{ij})-S.
$$

The prefix recursion is $K_j(y)F_j=F_{j-1}$, with $F_0=e_1$. The suffix recursion is $K_j(x)^t B(x)_j=B(x)_{j+1}$ for $j<n$. At $j=n$ the right side is the sums from successors in column $n+1$ (zero where absent), with a $1$ at row $m$ for the terminal corner.

Set $p_{ij}=F_{ij}/F_{i+1,j}$ for $i<m$, $p_{mj}=0$, and $T_j=I-\operatorname{diag}(p_{ij}) S^t$. For $1\le j<n$,

$$
 K_j(x)T_{j+1}=T_j K_{j+1}(y).
 \tag{3}
$$

Indeed putting $q_i=F_{ij}/F_{i,j+1}$, the respective diagonals of the two $K$ matrices are $p_{ij}+q_i$ and $p_{i-1,j+1}+q_i$, with $p_{0,j+1}=0$, by (2). The subdiagonals and diagonals of the products agree directly, and the superdiagonal equality follows from $q_i p_{i,j+1}=p_{ij} q_{i+1}$.

For an interval $[a,b]$ let $A^a_j(x)$ be the prefix vector starting at $(1,a)$ and $B^b_j(x)$ the suffix vector ending at $(m,b)$, for $a\le j\le b$. Equation (3) implies

$$
 A^a_j(x)=T_{j+1} A^{a+1}_{j+1}(y),\qquad
 B^{b+1}_{j+1}(y)=T_j^t B^b_j(x).
 \tag{4}
$$

For the first identity iterate the prefix recursion starting with $T_a e_1=e_1$. For the second iterate the transposed identity backwards starting with $T_{b+1}^t e_m=e_m$. Reading the last entry in the first identity at $j=b$ proves the first part of (1).

## 3. Triangular matrices for the extra paths

Fix $y=R x$, $w=Q_D x$, $u=R w$. Use the matrices $T_j$ of (3) for $x,y$ and denote their counterparts for $w,u$ by $\widehat T_j$. Put $W=A(w)$. For each interval of $D$ and each $a\le j\le b$ write

$$
 \alpha_j=A^a_j(w),\quad \gamma_j=B^b_j(x),\quad
 \beta_j=A^{a+1}_{j+1}(u),\quad \delta_j=B^{b+1}_{j+1}(y).
$$

Thus $\alpha_j=\widehat T_{j+1}\beta_j$ and $\delta_j=T_j^t\gamma_j$. Define the lower triangular matrix

$$
 (M_j)_{ik}=H^{-1}\sum_{[a,b]\ni j} c\,\alpha_{j,i}\delta_{j,k}
 \quad (k\le i),\qquad N_j=I-M_j.
$$

In particular $N_0=N_n=I$.

The mixed toggle equations for $w$ give

$$
 W_j=N_j F_j. \tag{5}
$$

Indeed $H W_{ij}/F_{ij}+\sum c\,\alpha_{j,i}\gamma_{j,i}=H$ by splitting the inclusive paths at $(i,j)$. From (4), $\gamma_{j,i}=\sum_{k\le i}(F_{kj}/F_{ij})\delta_{j,k}$ by triangular substitution. This proves (5). In all columns beyond $n$ we also have $W=F$ since there are no extra paths there. The prefix recursions therefore give $w=y$ strictly beyond $n$.

The central identity is

$$
 K_j(w)N_j=N_{j-1}K_j(y)\qquad(1\le j\le n).
 \tag{6}
$$

Both sides are lower triangular. For $i>k$ the terms involving the identity parts of $N$ agree. On the left the remaining terms, up to their common factor $-1/H$, are

$$
 \sum_{a\le j\le b} c\,(\alpha_{j,i}/w_{ij}-\alpha_{j,i-1})\delta_{j,k}
 =\sum_{a<j\le b} c\,\alpha_{j-1,i}\delta_{j,k},
$$

by the prefix recursion and $i>1$. On the right they are

$$
 \sum_{a\le j-1\le b} c\,\alpha_{j-1,i}
 (\delta_{j-1,k}/y_{kj}-\delta_{j-1,k+1})
 =\sum_{a<j\le b} c\,\alpha_{j-1,i}\delta_{j,k},
$$

by the suffix recursion and $k<m$. Thus the difference is diagonal. By (5) and the prefix recursions this difference annihilates $F_j$, including at $j=1$ since $N_0=I$. Every entry of $F_j$ is positive, proving (6).

Taking the diagonal entries in (6) and multiplying over $j$ gives the row product equality of (1). Cancellation is legitimate since $N_0=I$ and the diagonal recurrences propagate positive diagonals. The columns beyond $n$ already agree.

Now transpose (6) and use the suffix recursions to obtain

$$
 N_j^t B(w)_{j+1}=B(y)_{j+1}\qquad(0\le j<n).
 \tag{7}
$$

Indeed, the suffix boundary vectors just beyond $n$ agree since $w=y$ there and $N_n=I$. If (7) holds at the right boundary of column $j$, the transpose of (6) gives
$K_j(y)^t N_{j-1}^t B(w)_j=K_j(y)^t B(y)_j$.
The $K$ matrices are invertible, giving the induction.

Let $Z=B(w)_{j+1}$, so that $A(u)_{j+1}=H/Z$. Substitution in $\alpha_j=\widehat T_{j+1}\beta_j$ gives
$\beta_{j,k}=\sum_{i\ge k}(Z_i/Z_k)\alpha_{j,i}$.
Thus (7) reads

$$
 A(u)_{k,j+1} B(y)_{k,j+1}+\sum_{a\le j\le b} c\,\beta_{j,k}\delta_{j,k}=H.
$$

These are precisely the mixed toggle equations for $Q_{D^+}y=u$. At $j=0$ the sum is empty, and beyond column $n$ we use $w=y$ there and (2). The equations uniquely determine the result by forward substitution in sweep order. This proves (1).

## 4. Conjugacy and time averages

On a state $(x,v)$, with labels in $P,V$ respectively, use $\Phi(x,v)=(R x,v)$ with the indicated translation of $V$. This is a positive birational bijection. It intertwines the sweep of $P$ by (1). It also intertwines each toggle in $V$ individually since the contribution of any fixed portion in $V$ to its clique sum has factor $L_{ab}(x)$, preserved after shifting by (1). We can sweep $P$ first and $V$ second. Hence the full sweeps are conjugate.

Tropicalizing these positive identities gives the PL assertions. The map is a homeomorphism between the polytopes. Indeed $R$ and its reverse sweep preserve the ordinary polytope of $P$, and the maximal path sums for the cliques meeting $V$ correspond under the first part of (1), with sums maximized over portions in $P$. Both maps preserve every denominator grid because toggles use only integer constants, addition, subtraction and maxima.

Finally let $s_P$ sum the labels on $P$. By the last part of (1) after tropicalization, each row sum on $P$ in $\Phi(x,v)$ equals the corresponding row sum after the full source sweep. The labels of $V$ are unchanged in $\Phi$. Therefore $s\circ\Phi-s=s_P\circ T-s_P$. For a composition of conjugacies the potentials add after pullback, and an inverse conjugacy uses the negative transported potential. Compactness makes the resulting potential bounded, proving the claimed uniform estimate. The empty shape has a single state and requires no moves.

Every rational orbit lies on a finite invariant denominator grid and is periodic. For the almost-everywhere statement, hold all coordinates except one fixed. The admissible fiber is an interval $[0,h]$, and the corresponding PL toggle is the reflection $a\mapsto h-a$ on it. Thus each toggle preserves Lebesgue measure by Fubini, as does the full sweep. The polytope has positive finite volume for a nonempty stack since it contains a sufficiently small cube at zero. Apply Birkhoff's pointwise ergodic theorem to the bounded coordinate sum with normalized volume. The coboundary then gives convergence with the same limit at each matched point where this theorem gives convergence.

## Reproducible checks

Run `python3 check.py` from this directory. The script constructs the conflict graph and enumerates its maximal cliques independently of the path description. It tests conjugacy and the stronger per-row identity on 250 seeded stack moves, both at integral PL labels with varying cap and with exact positive rational birational coordinates at varying $H$. All 500 tests passed. These checks are supplementary.
