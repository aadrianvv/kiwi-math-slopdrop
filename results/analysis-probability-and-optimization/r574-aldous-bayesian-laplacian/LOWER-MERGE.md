# The entire lower tail: adding rare tree levels to an arbitrary high-girth spectrum

This deterministic-sequence result treats the lower spectral tail. It uses the probability estimates and continuity from [the posterior profile](PROOF.md) and [the empirical comparison](COMPARISON.md), and strengthens [the fixed-index comparison](FIXED-INDEX.md). No assumption is made on expansion or the shape of the true eigenvectors.

## 1. Lower-level counting and ordered approximation

Let $G_n$ be connected simple $d$-regular graphs on $n\to\infty$ vertices, $d\ge3$ fixed, with girth tending to infinity. Use the positive unnormalized Laplacian on counting measure. Write $\lambda_1^0\le\cdots\le\lambda_n^0$ for the unit-weight eigenvalues and $\lambda_1^W\le\cdots\le\lambda_n^W$ for the observed eigenvalues, including zero and every multiplicity. Let $t=t_n>0$, $t/\log n\to c\in(0,\infty)$. Observe independent $N_e\sim\mathrm{Pois}(t)$ on the edges. Either $W_e=N_e/t$, or the $W_e$ are conditionally independent $\mathrm{Gamma}(N_e+1,\mathrm{rate}\ t+\beta)$ for fixed $\beta\ge0$. Write
$$
 J(w)=1-w+w\log w \quad\text{or}\quad J(w)=(1-\sqrt w)^2
 \qquad(w\ge0;\ 0\log0=0)
$$
respectively. Set $E_-=d-2\sqrt{d-1}$ and
$$
 F_-(B)=\inf_{\substack{0\le w\le1,\ w=1\ \text{off a finite set}\\
                       \sum_e J(w_e)\le B}}
          \inf\sigma_{\ell^2(\mathbb T_d)}(L_w).
$$
For each $1\le k\le n$ form the deterministic extra level
$$
 \theta_{n,k}^-=F_-\!\left(\frac{1-\log k/\log n}{c}\right).
 \tag{1}
$$
Let $\mu^-_{n,j}$ denote the $j$th smallest member of the **multiset union** of $\{\lambda_i^0:1\le i\le n\}$ and $\{\theta_{n,k}^-:1\le k\le n\}$. For $j\le n$ it belongs to $[0,E_-]$ since all $n$ extra levels do. Let $N_0(x),N_W(x),D_-(x)$ count, respectively, true, noisy, and extra levels at most $x$.

**Theorem.** For any fixed $x,h$ with $0<x-h<x+h<E_-$, with probability tending to one,
$$
 N_0(x-h)+D_-(x-h)
 \ \le\ \#\{i:\lambda_i^W<x\}
 \ \le\ N_W(x)
 \ \le\ N_0(x+h)+D_-(x+h).
 \tag{2}
$$
Consequently
$$
 \mathbb E\max_{1\le j\le n}
 \left|\min\{\lambda_j^W,E_-\}-\mu^-_{n,j}\right|\longrightarrow0.
 \tag{3}
$$
For every deterministic $m_n=o(n)$ with $1\le m_n\le n$, one also has
$$
 \mathbb E\max_{1\le j\le m_n}
      |\lambda_j^W-\mu^-_{n,j}|\longrightarrow0.
 \tag{4}
$$

The counts add even with arbitrarily many coinciding levels. The inequalities allow a fixed arbitrarily small displacement in energy, not an assertion about exact counts at a discontinuity. In particular the result does not predict exact disconnection or exact zero multiplicities for the two models. At the tree edge and throughout the higher spectrum (3) is a **clipped** assertion only. Formula (4) removes this clipping on all sublinear index ranges, not all indices. When $\log m_n=o(\log n)$, the first $m_n$ extra levels are uniformly $F_-(1/c)+o(1)$ by continuity; then (4) reduces to comparison with $\min\{\lambda_j^0,F_-(1/c)\}$ for $j\le m_n$. For polynomially many modes the full merge retains their ordering instead.

## 2. Preparation

The finite-list estimates from the companions say that for a fixed number of independent edges the log probability divided by $t$ has upper limit at most $-\inf\sum J$ on compact sets, and lower limit at least $-\sum J(w_e)$ in every neighborhood of a strictly positive target. They follow from exponential Markov and exponential tilting, using the limiting normalized log mgfs of $t W_e$, namely $e^s-1$ and $s/(1-s)$ respectively near zero (on $\mathbb R$ and $s<1$ respectively for the finite optimizers). In particular for any fixed $\eta>0$,
$$
 \mathbb P(|W_e-1|>\eta)\le n^{-\rho_\eta}
 \tag{5}
$$
eventually, for some $\rho_\eta>0$, by a small positive and a small negative tilt. Also there exists a fixed $M>1$ such that $\max_e W_e\le M$ with probability tending to one, by using one fixed positive tilt and a union bound over $nd/2$ edges. On this event $\|L_W\|\le2dM$.

The unit tree bottom is $E_-$, and $F_-$ is continuous and nonincreasing with $F_-(0)=E_-$ and $F_-(d)=0$. For continuity at positive budgets shrink the weight differences toward one, using convexity of $J$, and at zero use $\max_e(1-w_e)\le1-J^{-1}(B)$ for $B<1$, with the decreasing branch of the inverse. At $d$ one can delete a full star. Thus for $0<y<E_-$ the number
$$
 A_-(y)=\min\{B\ge0:F_-(B)\le y\}
$$
is positive and $F_-(A_-(y))=y$. In particular $A_-$ is strictly decreasing, even without invoking strict decrease of $F_-$ in its intermediate regime. The count in (2) is exactly
$$
 D_-(y)=\left\lfloor n^{1-cA_-(y)}\right\rfloor .
 \tag{6}
$$

We use the following elementary localization fact. Join two edges whenever their minimum endpoint distance is at most a fixed integer $D$. For fixed $k$ there are $O_{d,D,k}(n)$ possible connected sets of $k$ edges, by bounded degree of this auxiliary graph. For any independent marking of edges with common probability at most $n^{-\rho}$, choose $k\rho>1$. With probability tending to one every marked component has fewer than $k$ edges. Indeed every larger connected set contains a connected $k$-set. The vertices in each such component lie in a ball of bounded radius, and for large $n$ this ball enlarged by $D+1$ is a tree ball. Distinct components have all endpoints separated by more than $D$. Every polynomial $p$ in $L_G$ of degree at most $D$ therefore restricts on the marked endpoints to a block diagonal matrix whose blocks agree with restrictions of $p(L_{1,T})$ on the unit tree. Here and below restriction of a matrix to a coordinate set means its principal submatrix. Equality follows by counting length-at-most-$D$ walks, including the diagonal terms $d$. The same statement holds for any union of uniformly bounded-diameter vertex sets separated by distances greater than $D$, independently of how they were chosen.

## 3. Almost orthogonality of outlying true modes to sparse sets

Fix $x,h$ as in (2), and let
$$
 Q=\mathbf1_{[0,x-h]}(L_G).
$$
For a vertex set $S$ let $P_S$ be its coordinate projection. For each integer $R\ge1$ the polynomial
$$
 p_R(z)=\left(\frac{2d-z}{2d-x+h}\right)^{2R}
$$
is at least one on $[0,x-h]$ and nonnegative on $[0,2d]$. Its norm on the unit tree is at most $r^{2R}$, where $r=(2d-E_-)/(2d-x+h)<1$. Therefore if $S$ is a union of bounded-diameter vertex sets separated by more than $2R$, for all sufficiently large $n$,
$$
 \|P_SQ\|^2=\|P_SQP_S\|\le\|P_Sp_R(L_G)P_S\|\le r^{2R}.
 \tag{7}
$$
The last inequality uses the block observation of §2. No bound on the number of sets or the dimension of $Q$ occurs.

In particular,
$$
 \|Q(L_W-L_G)Q\|\longrightarrow0\qquad\text{in probability}.
 \tag{8}
$$
For fixed $\eta>0$, edges with $|W_e-1|\le\eta$ contribute at most $2d\eta$ in norm. For the others, (5) and the localization fact for $D=2R$ show that their endpoint set $S$ satisfies (7) with high probability. All their form terms are supported on $S$. When $\max W_e\le M$, their total contribution after projection is bounded by $2d(M+1)r^{2R}$. For any prescribed tolerance, first choose $\eta$ small and $R$ large and fixed, then take $n\to\infty$.

## 4. Adding the two lower counts

The subspace $\mathrm{ran}(Q)$ has dimension $N_0(x-h)$ and, by (8), its noisy form is at most $(x-h/2)I$ with high probability. If $D_-(x-h)=0$ this suffices. Otherwise choose a unit, finitely supported tree test $f$ and a finite profile of strictly positive weights with cost $a<A_-(x-h)$ whose quotient is strictly below $x-3h/4$. Indeed the infimum at budget $A_-(x-h)$ equals $x-h$; shrink the defects a little and approximate by a finitely supported test using boundedness. Keep only the edges incident to the test support; constrain them to a small open neighborhood of the prescribed values so the copied quotient is below $x-h/2$.

Fix $R$ so large that $(2dM+x)r^R<h/4$. Choose at least $n/C$ candidate tree balls with their test supports and one-neighborhoods separated from those of other copies by more than $2R$. This is possible by bounded degree and diverging girth, since the test and $R$ are fixed. Their success events are independent with probability at least $n^{-ca'}$ each, where $a<a'<A_-(x-h)$ is fixed. If $D_-(x-h)\ge1$, the mean number of successes tends to infinity and exceeds $D_-(x-h)$ by a factor tending to infinity by (6). Variance is at most the mean. With high probability we may therefore select $D_-(x-h)$ successful copies.

Let $U$ be their span. Their disjoint supports have no edges between them, so the noisy form on $U$ is at most $(x-h/2)I$. For $v\in U$, both $v$ and $L_Wv$ are supported on the union $S$ of the selected one-neighborhoods. By (7), for any $u\in\mathrm{ran}(Q)$,
$$
 |\langle u,(L_W-xI)v\rangle|
 \le (2dM+x)r^R\|u\|\|v\| < (h/4)\|u\|\|v\|
$$
when both vectors are nonzero. Thus the shifted form on $u+v$ is strictly negative whenever $(u,v)\ne(0,0)$, by bounding the two diagonal terms by $-(h/2)(\|u\|^2+\|v\|^2)$. This also shows the sum is direct. Its dimension is the sum of the two counts, proving the left side of (2). No independence between (8) and the selected tests is needed.

## 5. Rank control for excess clusters

Choose
$$
 A_-(x+h)<A<A_-(x),\qquad g=F_-(A)-x>0,
$$
and $a_0\in(0,1)$ so close to one that $a_0(x+h)>x$ and $2d(1-a_0)<g/2$. Cap all weights at $a_0$. Set $H_T=a_0 L_{1,T}-xI$, which is strictly positive since $E_->x+h$. For a finite set of exceptional weights below $a_0$ of total cost at most $A$, let $M_S$ have columns $\sqrt{a_0-w_e}\,b_e$ with $b_e=\mathbf1_u-\mathbf1_v$ for either orientation of $e=uv$. Replacing the unit background by $a_0$ lowers the tree bottom by at most $2d(1-a_0)$. Thus
$$
 H_T-M_SM_S^*\succeq(g/2)I,\qquad
 \|M_S^*H_T^{-1}M_S\|\le1-\xi,\quad
 \xi=g/(2\|H_T\|)>0.
 \tag{9}
$$
The second inequality follows by conjugating the first by $H_T^{-1/2}$.

Choose a **square polynomial** $P$ such that
$$
 \max_{z\in[x+h,2d]}
 |P(z)-(a_0z-x)^{-1}|<\xi/(8d).
 \tag{10}
$$
Approximate the continuous positive inverse square root on the indicated interval by a real polynomial and square it. In particular $P\ge0$ also outside the approximation interval.

Mark the edges with $W_e<a_0$ and join them as in §2 with $D=\deg P$. With high probability each component has fewer than some fixed $k$ edges by (5). Retain components of cost at most $A$ and call the others excess. For each $l<k$, the expected number of connected $l$-sets of marked edges of cost greater than $A$ is at most $n^{1-cA+o(1)}$, by the compact-set upper bound on $[0,a_0]^l$ intersected with $\sum J\ge A$, and the counting bound of §2. Counting edges of these sets multiplies by at most $k$. It follows by Markov that, with high probability, the number $b$ of edges in excess components is at most $D_-(x+h)$. Indeed if $1-cA_-(x+h)>0$, the expectation bound is $o(D_-(x+h))$; if $1-cA_-(x+h)\le0$, the expectation tends to zero since $A>A_-(x+h)$. The event of a larger component was already excluded separately.

Let $M$ contain the defect columns on retained components. By (9), (10), and the block observation, $\|M^*P(L_G)M\|\le1-\xi+\xi/4$, since $\|M\|^2\le2d$ on either graph. There may be arbitrarily many low true modes outside the approximation interval. Let $\Pi$ be the spectral projection of $L_G$ onto $V=\mathrm{ran}\,\mathbf1_{(x+h,\infty)}(L_G)$. Commutation and nonnegativity of the square polynomial give
$$
 0\preceq M^*\Pi P(L_G)\Pi M\preceq M^*P(L_G)M.
 \tag{11}
$$
Hence replacing the polynomial on $V$ by the inverse of $(a_0 L_G-xI)|_V$ costs at most $\xi/4$ again, leaving norm strictly below one. If $V$ is zero the upper count is already trivial. Otherwise square-root conjugation on $V$ proves strict positivity there of the shifted capped form with only the retained defects. Restoring the excess defects preserves this positivity on the intersection of $V$ with the kernels of their $b$ incidence functionals. This is a subspace of codimension at most $N_0(x+h)+b$. Removing the cap only increases the form. Min–max proves the upper bound in (2), including multiplicities and the non-strict count.

## 6. Ordered consequences

For any mesh size $h>0$ sufficiently small use (2) simultaneously at all integer multiples $x$ of $h$ with $0<x-h<x+h<E_-$. Both clipped noisy values and the first $n$ ordered merged values lie in $[0,E_-]$. If their $j$th entries differ by more than $4h$, a mesh point lies strictly between them at distance greater than $h$ from both. If the noisy entry is smaller, $N_W(x)\ge j$ but $N_0(x+h)+D_-(x+h)<j$. If the merged entry is smaller, $N_0(x-h)+D_-(x-h)\ge j$ but $N_W(x)<j$. Either contradicts (2). Let $h\downarrow0$; boundedness yields (3).

Finally a fixed unit-weight finitely supported tree test has quotient below $E_-+\epsilon$ for any prescribed $\epsilon>0$. On each of linearly many disjoint separated candidate balls the relevant weights tend in probability to one by (5), so with high probability a positive fraction of the copies have quotient below $E_-+2\epsilon$. Their span gives $\lambda_{m_n}^W\le E_-+2\epsilon$ with high probability for any $m_n=o(n)$. Thus clipping changes this range by $o_{\mathbb P}(1)$ uniformly. The trace bound
$$
 \lambda_{m_n}^W\le\frac{2\sum_e W_e}{n-m_n+1}
$$
has uniformly bounded second moment by Cauchy–Schwarz and the edge moment bounds, so (4) follows. This is an absolute spectral approximation, not a relative estimate or a fluctuation law.
