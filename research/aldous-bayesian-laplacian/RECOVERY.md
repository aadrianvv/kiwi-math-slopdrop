# The all-time crossover for worst absolute posterior spectral loss

Research manuscript on recovery of the true spectrum, not merely concentration around a posterior mean. It does not use a variance theorem. The homogeneous random-matrix term is prior: [Jiang (2012), Assumption A6 and Theorem 1(i)–(ii)](https://link.springer.com/content/pdf/10.1007/s00440-011-0357-4.pdf#page=5) gives the leading shifts of the second-smallest and largest eigenvalues in probability in the respective regimes. We give a direct proof in this particular law. The issue here is the **uniform** worst error over heterogeneous deterministic rates and arbitrary supports, including times when observation noise and deterministic prior bias are comparable.

## 1. Statements

Fix $A>0$ and $\beta\ge0$. For each $n\ge2$, consider all deterministic connected simple graphs on $n$ vertices with known support and arbitrary deterministic rates $0<a_e\le A$ on their edges. Missing edges are absent throughout. At any prescribed time $t=t_n>0$, independently on edges take
$$
 N_e\sim\operatorname{Pois}(ta_e),\qquad
 W_e\mid\mathcal N\sim\operatorname{Gamma}(N_e+1,\operatorname{rate}\ p),\qquad
 p=t+\beta,\quad\mathcal N=(N_e)_e ,
$$
with conditional independence. This includes the normalized flat posterior for $\beta=0$ and the proper $\operatorname{Exp}(1)$ prior for $\beta=1$. For a real weight array $w$ write
$$
 L_w=\sum_{i<j} w_{ij}(e_i-e_j)(e_i-e_j)^* ,
$$
the unnormalized Laplacian on counting measure. Write $\lambda_j^0,\lambda_j$ for the eigenvalues of $L_a,L_W$ respectively in **increasing** order, including the constant mode. Both matrices annihilate constants, so the gap is the minimum on the fixed space $\mathcal H=\mathbf1^\perp$.

Put
$$
 \begin{gathered}
 b=\frac{t\log n}{n},\qquad
 H=\beta A-1+2\sqrt{Ab},\qquad
 U=\max_{0\le x\le A}\big(1-\beta x+2\sqrt{xb}\big),\\
 F_{\rm gap}=\max\{1,H\},\qquad
 F_{\rm all}=\max\{U,H\}
    =\max_{0\le x\le A}\big(|1-\beta x|+2\sqrt{xb}\big).
 \end{gathered}
 \tag{1}
$$
Here $U$ is attained at $x_+=\min(A,b/\beta^2)$ for $\beta>0$, and at $x_+=A$ for $\beta=0$. The equality for $F_{\rm all}$ follows because $\beta x-1+2\sqrt{xb}$ is nondecreasing in $x$. Both $F$'s are comparable to $1+\sqrt b$ with constants depending only on $A,\beta$: for the lower bound use $\max(1,2\sqrt{Ab}-1)\ge\max(1,\sqrt{Ab})$.

**Theorem.** For **every** sequence $t_n>0$, set
$$
 D_{\rm gap}=|\lambda_2-\lambda_2^0|,\qquad
 D_{\rm all}=\max_{1\le j\le n}|\lambda_j-\lambda_j^0|.
$$
For each $h\in\{\mathrm{gap},\mathrm{all}\}$,
$$
 \sup_{G,a}\mathbb E\left[\left(\frac{pD_h}{n F_h}-1\right)_+\right]\to0,
 \qquad
 \sup_{G,a}\mathbb E D_h\ \sim\ \frac{n F_h}{p}.
 \tag{2}
$$
For each loss there are deterministic homogeneous complete graphs (rates may depend on $n$ and differ for the two losses) on which $pD_h/(nF_h)\to1$ in $L^1$. No lower bound on the positive true rates is imposed. The same conclusions hold with the ordered posterior means $\mathbb E[\lambda_j\mid\mathcal N]$ in place of $\lambda_j$; these are not the eigenvalues of a posterior mean matrix.

Expectations for the drawn spectrum average over counts and posterior draws. Equivalently, the posterior expectation of the nonnegative excess in (2) goes to zero in $L^1$ over the data uniformly over the class. On each witness the conditional expectation of the normalized absolute difference from one goes to zero in $L^1$ over the data. No almost-sure assertion across times, nor a Gaussian representation after conditioning on counts, is intended.

In particular at $t/(n\log n)\to c\in(0,\infty)$ both sharp worst absolute errors tend to $2\sqrt{A/c}$. Uniform absolute recovery in probability or in mean holds **if and only if** $t/(n\log n)\to\infty$. Indeed $nF_h/p$ is comparable to $(n+\sqrt{nt\log n})/(t+\beta)$, which tends to zero exactly under this condition. Along any offending sequence there is a subsequence where this scale stays bounded away from zero, and the witnesses in (2) rule out recovery there. For the drawn spectrum, uniform convergence in probability means for every $\epsilon>0$ that $\sup_{G,a}\mathbb P(D_h>\epsilon)\to0$. Equivalently for every $\epsilon,\delta>0$,
$$
 \sup_{G,a}\mathbb P_{\mathcal N}\big(\mathbb P(D_h>\epsilon\mid\mathcal N)>\delta\big)\to0 ,
$$
since for $0\le Z\le1$ one has $\delta\mathbb P(Z>\delta)\le\mathbb E Z\le\delta+\mathbb P(Z>\delta)$.

The crossover is not just the maximum of a bias bound and a noise bound. For instance with the flat posterior, $F_{\rm all}=1+2\sqrt{Ab}$ while $F_{\rm gap}=\max(1,2\sqrt{Ab}-1)$. At $b\to0$ both factors tend to $\max(1,\beta A-1)$, covering bounded times and times tending to zero. At intermediate times an interior rate can maximize the all-rank loss.

## 2. Reduction to a deterministic matrix and random diagonal

All estimates below are uniform in the support, rates and $t>0$. With independent standard normals $G_e,H_e$ on each present edge, the **annealed** law is
$$
 pW_e\ \stackrel{\rm law}=\ \tfrac12\big((G_e+\sqrt{2ta_e})^2+H_e^2\big).
$$
Indeed both mgfs are $(1-s)^{-1}\exp(ta_e s/(1-s))$ for $s<1$. On this auxiliary realization set $g_e=\sqrt{a_e}G_e$, $u_e=(G_e^2+H_e^2)/2-1$, $v_e=1-\beta a_e$, taking all three arrays zero on missing edges. Then
$$
 p(L_W-L_a)=L_v+\sqrt{2t}\operatorname{diag}(R_i)+T,\qquad
 R_i=\sum_{e\ni i} g_e,\quad T=L_u-\sqrt{2t}\,B_g,
 \tag{3}
$$
where $B_g$ is the symmetric adjacency matrix of $g$, with zero diagonal. There is no need for independence between $R_i$ and $T$. We will use
$$
 \mathbb E\|T\|=O_A(n^{3/4}+\sqrt{nt})=o\big(n(1+\sqrt b)\big).
 \tag{4}
$$

For $L_u$ write it as a diagonal of row sums minus an adjacency matrix. The entries on edges are independent, centered, with bounded fourth moments. The expectation of the fourth power of the diagonal norm is bounded by the sum of the fourth moments of the row sums, $O(n^3)$ by expansion. For the adjacency the norm to the fourth power is at most the trace of its fourth power; any contributing closed four-step walk uses at most two distinct edges and hence at most three vertices. Its expected product is bounded, giving $O(n^3)$ again. In particular this entire term costs $o(n)$ even when the prior bias dominates.

For $B_g$ choose a $1/4$-net of the real unit sphere with at most $9^n$ points by the disjoint-ball bound. On each fixed unit $f$ the Gaussian $f^*B_g f$ has variance bounded by $4A\sum_{i<j} f_i^2 f_j^2\le2A$. The expected maximum absolute value on the net is bounded by $\sqrt{4A\log(2\cdot9^n)}$ by exponential moments. The norm is at most twice that maximum by approximating a norm-maximizing unit vector. Thus $\mathbb E\|B_g\|=O(\sqrt{An})$, proving (4) with no loss of the leading constant.

## 3. Heterogeneous rows and a small exceptional set

Normalize the degree and total true rate of row $i$ by $n$, not by its own degree:
$$
 q_i=\frac{\deg(i)}n,\qquad
 x_i=\frac1n\sum_{e\ni i}a_e,\qquad
 0<x_i\le A q_i,\quad q_i\le1.
$$
The bias diagonal is $n(q_i-\beta x_i)$ and the Gaussian row variance is $n x_i$. Neither quantity need be common across rows; the bias can change sign even among edges of one row. Set
$$
 Z=\max_i\frac{|R_i|}{\sqrt{2n x_i\log n}} .
$$
The union bound gives $\mathbb E(Z-1)_+\le\int_1^\infty2n^{1-z^2}dz\le1/\log n$. Thus simultaneously
$$
 \frac{\sqrt{2t}}{n}|R_i|
 \le 2\sqrt{x_i b}+2\sqrt{A b}(Z-1)_+ .
 \tag{5}
$$

It remains to justify using a **diagonal** bias on the unusually noisy rows. Put $S=\{i:|R_i|>\sqrt n(\log n)^{1/4}\}$. Then
$$
 \mathbb E|S|/n\le2\exp(-\sqrt{\log n}/(2A))=o(1).
$$
Delete all **off-diagonal** entries of $L_v$ incident to $S$, retaining **every** diagonal entry. The norm cost is at most $(1+\beta A)\sqrt{2n|S|}$ by Hilbert–Schmidt, hence $o(n)$ in expectation, irrespective of dependence on $S$. This makes $S$ a diagonal block, and retains the original principal compression of $L_v$ on $S^c$. There the Gaussian diagonal has norm at most $\sqrt{2tn}(\log n)^{1/4}=o(n(1+\sqrt b))$. These errors, (4), and the common positive error from (5) multiplied by $n$ have total expectation $o(n(1+\sqrt b))$.

On the full space, $L_v\preceq n I$ and $-L_v\preceq n(\beta A-1)_+ I$, by coefficient comparison with $\sum_{i<j}(e_i-e_j)(e_i-e_j)^*=n I-\mathbf1\mathbf1^*$. These upper bounds persist under every principal compression, even one chosen using the noise. On $S$ the upper diagonal bound from (5) in units of $n$, up to the stated error, is
$$
 q_i-\beta x_i+2\sqrt{x_i b}
 \le1-\beta x_i+2\sqrt{x_i b}\le U.
$$
In the other direction it is
$$
 \beta x_i-q_i+2\sqrt{x_i b}
 \le(\beta A-1) q_i+2\sqrt{A b q_i}\le F_{\rm gap}.
 \tag{6}
$$
For the last step the maximum over $0\le q\le1$ is at $q=1$ if $\beta A\ge1$. Otherwise put $h=1-\beta A\in(0,1]$, $s=\sqrt{Ab}$; the concave quadratic $-h y^2+2s y$ in $y=\sqrt q\in[0,1]$ is maximized at $1$ if $s\ge h$, and otherwise has maximum $s^2/h\le h\le1$. The latter is absorbed by the upward gap scale. This step prevents treating bias and variance as though their separate suprema could always be attained on the same low row.

Consequently there is a nonnegative random error $E$ with $\mathbb E E=o(n(1+\sqrt b))$ uniformly, such that
$$
 \lambda_{\max}\big(p(L_W-L_a)\big)\le n U+E,\qquad
 \lambda_{\max}\big(p(L_a-L_W)\big)\le n F_{\rm gap}+E.
 \tag{7}
$$
These are full-space bounds; no preservation of the constant vector after deletion is needed. By min-max every ordered displacement is bounded in each direction by the respective right side. This proves the first conclusion of (2) for all ranks.

For the upward gap displacement a better bound is available. Choose any deterministic unit minimizing vector $f$ for $L_a$ on $\mathcal H$ and test $L_W$ against it. Since $L_v\preceq n I$,
$$
 p(\lambda_2-\lambda_2^0)
 \le n+\sqrt{2t}\sum_i f_i^2 R_i+\|T\|.
$$
The expected absolute value of the Gaussian term is at most $\sqrt{2t}\sum_i f_i^2\sqrt{nA}=\sqrt{2tnA}=o(n(1+\sqrt b))$, even for a localized $f$. Combining with (7) proves the claimed upper bound for the gap. Taking an arbitrary maximizing noisy vector instead would incorrectly charge the upward gap the full extreme-row term.

## 4. Complete-graph witnesses at every time

On a complete graph of common true rate $0<x\le A$, possibly depending on $n$, the true restriction is $nx I$ on $\mathcal H$, and the bias restriction is $n(1-\beta x)I$. The Gaussian row vector has law
$$
 (R_i)_{1\le i\le n}\ \stackrel{\rm law}=
 \big(\sqrt x(\sqrt{n-2}\,Z_i+Z_0)\big)_{1\le i\le n},
$$
for iid standard normals, by the common off-diagonal covariance $x$. Thus
$$
 \frac{\max_i R_i}{\sqrt{2xn\log n}}\to1,\qquad
 \frac{\min_i R_i}{\sqrt{2xn\log n}}\to-1
 \quad\text{in }L^1 ,
$$
uniformly in $x>0$. Indeed the upper tail for the independent maximum follows by the union bound. For $z=(1-\epsilon)\sqrt{2\log n}$, $0<\epsilon<1$, the normal upper tail is at least a constant times $z^{-1}e^{-z^2/2}$ for large $n$ by integration from $z$ to $z+1/z$. Multiplication by $n$ gives a diverging lower bound, providing the other tail by independence. The union bound integrated for the absolute maximum gives uniform integrability after normalization; the shared term is negligible.

The minimum and maximum quotients of $\operatorname{diag}(R_i)$ on $\mathcal H$ have the same respective asymptotics. For instance the minimum is at least $\min_i R_i$ and testing the normalized centered coordinate at that row changes its quotient from $\min_i R_i$ by at most $2\max_i|R_i|/n$: the normalized squared mass off that coordinate is $1/n$. The maximum is analogous. By (3)–(4) this gives
$$
 \begin{aligned}
 \frac{p(\lambda_2-nx)}{n}&=1-\beta x-2\sqrt{xb}+o_{L^1}(1+\sqrt b),\\
 \frac{p(\lambda_n-nx)}{n}&=1-\beta x+2\sqrt{xb}+o_{L^1}(1+\sqrt b).
 \end{aligned}
 \tag{8}
$$
The remainders divided by $1+\sqrt b$ go to zero in $L^1$ uniformly for all $t>0$ and $0<x\le A$.

If $H\ge1$, choose $x=A$ for the gap lower witness, so that the signed downward displacement in (8) attains $F_{\rm gap}$. Otherwise choose $x=A/(n(1+b))>0$, giving $1-\beta x-2\sqrt{xb}=1+o(1)$. For all ranks take $x=A$ with the downward gap if $H\ge U$, and $x=x_+$ with the upward top eigenvalue otherwise. These choices work separately at each $n$, even if the dominant branch changes infinitely often. Thus for each loss a deterministic choice of rank and sign achieves normalized value tending to one in $L^1$. Together with the uniform positive-excess bounds already proved, this establishes both the witnesses and the expectation equivalents.

Finally, for the posterior means of ordered eigenvalues the upper bounds follow by conditional Jensen for the convex losses and their positive excesses. Each attaining signed coordinate in (8) keeps its $L^1$ approximation after conditioning by contraction. This proves the remaining claims, including the distinction between the two types of posterior statement.

## 5. Relation to prior work

The question about absolute recovery is a uniform version of part (ii) of [Aldous's Bayesian graph Laplacian problem](https://www.stat.berkeley.edu/~aldous/Research/OP/gap_ion.html), under a specified deterministic bound and known-support convention. It is not a graph-by-graph converse. For a homogeneous complete graph the weights have mean $(1+tx)/p$ and variance $(1+2tx)/p^2$. Their centered cumulants of order $j\ge2$ are $((j-1)!+j!\,tx)/p^j$, so the standardized eighth moments stay bounded for every $t,x$. Thus Jiang's triangular-array result already supplies the leading homogeneous lower and upper shifts in probability after centering at the mean matrix (Theorem 1(i)–(ii), with nonnegative homogeneous mean for the upper estimate), even beyond the range where that shift controls the true error. [Ding–Jiang (2010), Theorem 1(a)](https://arxiv.org/pdf/1011.2608#page=4), applied to both signs of the centered standardized weights, already gives both homogeneous shifts; on the orthogonal complement of constants the removed mean is a scalar matrix. [Bandeira, Theorems 3.1–3.2](https://arxiv.org/pdf/1504.03987#page=8) treat diagonal dominance for centered Laplacians with equal row variance sums under boundedness conditions. The formulas (1) instead optimize the **true-target** errors over arbitrary deterministic supports and heterogeneous edge rates; in the crossover the bias cannot be discarded or maximized separately from the noise. No claim of a new homogeneous extreme-value law is made.
