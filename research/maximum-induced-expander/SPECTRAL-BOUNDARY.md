# Boundary-aware induced expansion by spectral cuts and vertex updates

Here we remove the LP and SDP solvers from the guarantee **against actual induced subgraphs**. The proof uses only a local spectral partition procedure, scalar weight updates and the product potential on an unknown target. It does not assume that the target is known or has a specified boundary, and it does not round arbitrary feasible SDP values. This is a deterministic polynomial-bit algorithm. Oveis Gharan–Rezaei’s [Theorem 1.3](https://arxiv.org/pdf/1511.02786#page=6) already gives a solver-free greedy guarantee with a different dependence. The new assertion is the boundary-sensitive square-root loss without a conic solver, not the first spectral or greedy approach. It is not claimed to be nearly linear, or to settle the fast-runtime question in [Oveis Gharan–Rezaei, §6](https://arxiv.org/pdf/1511.02786#page=17).

## 1. Theorem

Let $G$ be an undirected graph on $n$ vertices, with nonnegative rational edge capacities $c_{ij}$. Remove zero edges and loops and combine parallel edges. Write $L_{c[S]}$ for the positive unnormalized Laplacian on $S$ with capacities of internal edges only, $\lambda_c(S)=\lambda_2(L_{c[S]})$, and
$$
 h_c(S)=\frac1{|S|}\sum_{ij:\ i\in S,\ j\notin S} c_{ij}.
$$
A crossing edge is counted once. Let $2\le s=\delta n\le n$ be rational.

**Theorem.** In deterministic polynomial time, including bit complexity, one can return a single induced set $B$ with $|B|\ge\max(2,3s/8)$ satisfying simultaneously for all sets $S$ with $|S|\ge s$ and $\lambda_c(S)>0$,
$$
 \lambda_c(B)\ \ge\
 \frac{a\,\lambda_c(S)}{(1+\log(1/\delta))^2}
      \exp\!\left(-A\sqrt{h_c(S)/\lambda_c(S)}\right)              \tag{1}
$$
for absolute $a,A>0$. No boundary guarantee on $B$ is asserted.

Since $h_c(S)$ is at most the maximum weighted degree, this includes an optimum-relative version of square-root rounding. The distinction is that no feasibility or optimization oracle for the relaxation is needed. The spectral primitive used below involves induced eigenvalue tests, not general semidefinite optimization.

## 2. Primitive and trial parameters

For now fix a graph with capacities $w$ and a pair of rational parameters
$$
 0<\lambda\le H\le D,\qquad D\ge\max_i\sum_j w_{ij}.
$$
In one trial we seek the guarantee of (1) with $\lambda,H$ in place of $\lambda_c(S),h_c(S)$, in this graph. The trial is required to succeed only if some $S$ has
$$
 |S|\ge s,\qquad \lambda_w(S)\ge\lambda,\qquad h_w(S)\le H .         \tag{2}
$$
We shall make no use of this unknown set in the algorithm.

**Local primitive.** We use the [spectral partition certificate, §§2–4](SQRT-ROUNDING.md#4-a-local-partition-certificate-for-any-prescribed-vertex-masses) with
$$
 J=10^{18}(1+\lceil\log_2(n/s)\rceil).
$$
On any vertex set $U$ with prescribed nonnegative masses, it records induced sets of size at least $\max(2,3s/8)$ with quotients $\rho$ between their actual gap and twice that gap. It also produces a map $\Phi_i=v_i e_{\mathrm{cell}(i)}$, $0\le v_i\le1$, whose labels are orthonormal, whose cells have size strictly below $3s/4$, and with $v_i=1$ on vertices of at least half the prescribed mass. Its energy on internal edges with weights $w$ is at most $C_0\gamma J^2 |U|$, where $\gamma$ bounds all recorded quotients, zero if none. A small initial $U$ is a single cell with constant unit label. The primitive uses no SDP witness.

For completeness the extension of that primitive from unit to rational capacities requires only the following changes. Use induced $w$-Rayleigh quotients in the active sets. The common-active-prefix estimate on pairs in §2, the four-wise projection in §3, and the threshold margin estimates in §4 are pointwise edge estimates or linear expectations of nonnegative sums; summing with factors $w_{ij}$ preserves the proof. The counted sizes and prescribed masses are unchanged. For a connected $m$-vertex induced set with internal capacities in $[w_-,w_+]$, $w_->0$, the gap is between $w_-/m^2$ and $m w_+$ by a path from a minimum to a maximum of a centered unit vector and comparison to a complete graph. Double the rational test value from $w_-/(2m^2)$ until the first negative direction of $L_{w[U]}-\tau I$ on the centered subspace. Congruence and back substitution produce the required rational witness; a disconnected set uses a zero-energy component contrast. At size two use the exact gap. This takes polynomial bit complexity by the minor bounds and rational threshold/seed implementation of [§7](SQRT-ROUNDING.md#7-deterministic-polynomial-implementation). The update scheme below bounds the bits of the prescribed masses as well.

## 3. Two ways to decrease the total weight

Start with $p_i=1$ for every vertex; all $p_i$ will remain positive. Write
$$
 P=\sum_i p_i,\qquad
 I=\sum_{ij\in E} w_{ij}\frac{(p_i-p_j)^2}{p_i+p_j}.
$$
All undirected squared-difference sums in the proof count edges once. We describe ideal, rational one-step updates $\widehat p_i$ before upward rounding. Unless a candidate is returned, the updates have the two properties
$$
 \sum_i\widehat p_i\le (1-\lambda/(1024D))P,\qquad
 \sum_{i\in S}\log(\widehat p_i/p_i)\ge0
          \quad\text{for every $S$ satisfying (2)}.              \tag{3}
$$

### 3.1. Large density variation: diffusion

If $I\ge8HP$, put
$$
 d_i=\sum_j w_{ij}\frac{p_j-p_i}{p_i+p_j},\qquad
 t_i=d_i/(2D),\qquad
 \widehat p_i=p_i(1+H/D)(1+t_i+t_i^2).
$$
Here $|t_i|\le1/2$. The signed terms cancel on the internal edges of any $S$, so $\sum_{i\in S}d_i\ge-h_w(S)|S|$. Also
$$
 \sum_i p_i d_i=-I,\qquad
 \sum_i p_i d_i^2
 \le D\sum_{ij\in E}w_{ij}(p_i+p_j)
                \frac{(p_i-p_j)^2}{(p_i+p_j)^2}
 =DI
$$
by weighted Cauchy–Schwarz at each vertex. Thus
$$
 \sum_i\widehat p_i\le(1+H/D)(P-I/(4D))
   \le(1+H/D)(1-2H/D)P\le(1-H/D)P.
$$
The branch itself forces $H\le D/8$, since $I\le DP$. For $|t|\le1/2$ one has $\log(1+t+t^2)\ge t$ by differentiation. Since $\log(1+H/D)\ge H/(2D)$, the product inequality in (3) follows immediately. This update uses the outside boundary of a competitor only in its analysis.

### 3.2. Small density variation: spectral maps

If $I<8HP$, use
$$
 \ell(u)=j+u/2^j-1,\quad j=\lfloor\log_2 u\rfloor,\qquad
 W=\lceil1024\sqrt{H/\lambda}\rceil,\qquad
 \theta_{i,a}=(1-|\ell(p_i)-aW|/W)_+\quad (a\in\mathbb Z).
$$
For $U\ge V>0$,
$$
 V(\ell(U)-\ell(V))^2
 \le 4V\log^2(U/V)
 \le 4(U-V)^2/U
 \le 8(U-V)^2/(U+V).                                             \tag{4}
$$
Indeed $\ell'(u)\le2/u$ on each linear piece, and $\log r\le(r-1)/\sqrt r$ for $r\ge1$ by $2\sinh(x/2)\ge x$ for $x\ge0$. Set $x_{ij}=w_{ij}\min(p_i,p_j)$. At most four windows contribute on an edge, each tent Lipschitz with constant $1/W$ in $\ell$. Hence
$$
 \sum_{ij\in E}x_{ij}\sum_a(\theta_{i,a}-\theta_{j,a})^2
 \le32 I/W^2 .                                                     \tag{5}
$$

Assign each vertex to one window with $\theta_{i,a}\ge1/2$, breaking ties deterministically. In each nonempty $U_a=\{i:\theta_{i,a}>0\}$ run §2 with prescribed masses $p_i$ for the assigned vertices and zero for the rest. Write $\gamma$ for the maximum quotient recorded in this step, zero if none. Extend the local maps $\Phi_i^a$ by zero outside their windows and set
$$
 X_i=(\theta_{i,a}\Phi_i^a)_a
$$
in an orthogonal direct sum. Their coordinates are nonnegative. The two adjacent tents sum to one, so $\|X_i\|^2\le1$. At least $P/2$ of the weight has margin one in its assigned window and thus squared norm at least $1/4$. In particular
$$
 \sum_i p_i\|X_i\|^2\ge P/8 .                                     \tag{6}
$$

Within any window the $p_i$ ratio is at most $2^{2W+1}$ since the integer dyadic levels differ by at most $2W$. Every vertex belongs to at most two windows, so $\sum_a |U_a|\max_{i\in U_a}p_i\le2^{2W+2}P$ over nonempty windows. Using $\|uF-vG\|^2\le2(u-v)^2+2\min(u,v)^2\|F-G\|^2$ for nonnegative scalars and vectors in the unit ball, the second term is charged only inside a window. By (5) and §2 we obtain
$$
 \begin{split}
 E_x(X)&:=\sum_{ij\in E} x_{ij}\|X_i-X_j\|^2\\
       &\le64 I/W^2 +2 C_0\gamma J^2\,2^{2W+2}P\\
       &\le\lambda P/2048 +2 C_0\gamma J^2\,2^{2W+2}P .
 \end{split}                                                       \tag{7}
$$

**Success test.** If $E_x(X)>\lambda P/512$, (7) forces $\gamma\ge c_1\lambda 2^{-2W}/J^2$ for an absolute $c_1>0$. Return the candidate with largest recorded quotient. Its actual gap is at least $\gamma/2$ and its size is as required. No exponential quantity need be evaluated in this test.

**Otherwise update.** Charge each edge $ij$ to the endpoint with **smaller** $p$, breaking ties deterministically. Let $v_i$ now denote the total $w_{ij}\|X_i-X_j\|^2$ of edges charged to $i$. Then
$$
 0\le v_i\le2D,\qquad \sum_i p_i v_i= E_x(X)\le\lambda P/512.
$$
The first upper bound uses nonnegative coordinates and norms at most one. For any $S$ as in (2), *every internal edge is charged somewhere in $S$*, and any extra charge from outside is nonnegative. Therefore
$$
 \begin{split}
 \sum_{i\in S} v_i
 &\ge\sum_{ij\in E(G[S])}w_{ij}\|X_i-X_j\|^2\\
 &\ge\lambda\sum_{i\in S}\|X_i-\bar X_S\|^2
 \ge\frac{\lambda}{4}\sum_{i\in S}\|X_i\|^2 .                     \tag{8}
 \end{split}
$$
For the last step, each individual coordinate of the direct sum is supported on one cell of size less than $3s/4\le3|S|/4$. Thus its squared sum on $S$ is at most $3|S|/4$ times its sum of squares there, by Cauchy–Schwarz; sum this over coordinates. There is no assumption that $S$ stays within a window or that the charges from its exterior are small.

Set
$$
 \widehat p_i=p_i(1+a_i-b_i),\qquad
 a_i=v_i/(4D),\qquad b_i=\lambda\|X_i\|^2/(64D).
$$
Here $0\le a_i\le1/2$ and $0\le b_i\le1/64$, so all weights remain positive. By (6),
$$
 \sum_i\widehat p_i
 \le P+\lambda P/(2048D)-\lambda P/(512D)
 \le (1-\lambda/(1024D))P .
$$
Moreover $\log(1+a_i-b_i)\ge\log(1+a_i)+\log(1-b_i)\ge a_i/2-2b_i$. Summing and using (8) proves the second assertion of (3). This establishes both updates.

## 4. Finite trial length and exact arithmetic

After a nonsuccessful step replace each $\widehat p_i$ by an upward dyadic rounding $p_i^+$ with
$$
 \widehat p_i\le p_i^+\le(1+\lambda/(2048D))\,\widehat p_i .
$$
For example take $j=\lfloor\log_2\widehat p_i\rfloor$ and round upward to a multiple of $2^{j-b}$ with $b=\lceil\log_2(2048D/\lambda)\rceil$. Thus the product on every target $S$ does not decrease while $P$ shrinks by a factor at most $1-\lambda/(2048D)$. From the initial weights it follows by arithmetic–geometric mean that $P\ge |S|\ge s$ at every step whenever (2) holds. After
$$
 T=\left\lceil4096(D/\lambda)(1+\lceil\log_2(n/s)\rceil)\right\rceil
$$
nonsuccessful updates the total would instead be strictly below $s$, since $P\le n\exp(-T\lambda/(2048D))$. The trial either succeeds or ends after $T$ steps. In the latter case (2) cannot hold; no promise of failure when (2) is false is necessary.

Every rounded update changes each weight by a factor between $1/2$ and $4$, by the explicit formulas. Hence all dyadic exponents have magnitude $O(T)$, and the rounded weights have $O(T+b)$ bits even when represented as ordinary fractions. One unrounded update uses only polynomially many rational operations of polynomial bit length: sums over edges of the fractions in §3.1, or the spectral primitive, tent values, and sums of squared distances in §3.2. The rounding resets the sizes before another update. Each window index and $W$ itself can be computed by integer comparisons. There are at most $2n$ nonempty windows in one step, and only these are processed. A trial takes $O((D/\lambda)(1+\log(n/s)))$ rounds, polynomial bit complexity when $D/\lambda$ is polynomially bounded. The next step makes this true even for arbitrary rational input capacities.

## 5. Capping and guessing without losing a target

Let $\Delta$ be the original maximum weighted degree. If there is no connected component of size at least $s$, there is no positive-gap target and one may return the full vertex set. Otherwise let $c_-$ be the minimum positive capacity and $L=c_-/n^2$. Any positive target gap lies in $[L,2\Delta]$ by the path estimate and the maximum-degree bound.

**Capping lemma.** For each trial $\lambda>0$ replace every capacity by $w_e=\min(c_e,n^3\lambda)$. If $\lambda_c(S)\ge2\lambda$, then $\lambda_w(S)\ge\lambda$.

To see this, take any zero-sum unit vector $b$ on $S$. Orient the induced edges and write $R$ for their vertex-by-edge incidence matrix. On the connected induced graph the minimum flow energy for divergence $b$ is
$$
 \min_{Rf=b}\sum_e f_e^2/c_e=b^* L_{c[S]}^\dagger b .
$$
Indeed take potentials $u=L_{c[S]}^\dagger b$ and $f_e=c_e(R^*u)_e$; the cross term against every zero-divergence perturbation vanishes. Every such minimizing edge current has absolute value at most $\sum_{i:b_i>0}b_i\le\sqrt n/2$. For an edge with nonzero current take a potential threshold strictly between its endpoints. All currents across that cut flow from high to low potential, so this edge current is bounded by the net divergence on the high side. Using the same flow at the capped capacities adds at most
$$
 \sum_e f_e^2/(n^3\lambda)\le (n^2/2)\,(n/4)/(n^3\lambda)=1/(8\lambda)
$$
to its energy. The maximum of $b^* L^\dagger b$ over centered unit vectors is the reciprocal gap. Thus $1/\lambda_w(S)\le1/(2\lambda)+1/(8\lambda)<1/\lambda$. This proves the lemma. Also $h_w(S)\le h_c(S)$ by construction.

Use the dyadic trial values $\lambda=\Delta,\Delta/2,\dots$ down to and including the first value at most $L/2$. For each $\lambda$ cap as above and take
$$
 D=\max\left(\lambda,\max_i\sum_j w_{ij}\right)\le n^4\lambda .
$$
Use budgets $H=\lambda,2\lambda,\dots$ up to $D$, replacing the first value at least $D$ by $D$ and stopping there. Run every trial. Among successes select the candidate with the largest recorded quotient, even across differently capped graphs. The trial supplies a lower bound on the recorded quotient via (7), and **half the quotient** is always a lower bound for the original gap of that candidate: undoing a cap only adds positive semidefinite induced energy.

For each target $S$, choose a trial with $\lambda_c(S)/4\le\lambda\le\lambda_c(S)/2$. The capped gap is at least $\lambda$. There is a budget obeying
$$
 h_w(S)\le H\le2\max(\lambda,h_c(S)).
$$
This trial satisfies (2) and must succeed. Its exponent bound in (7) uses $\sqrt{H/\lambda}\le\sqrt{2}\max(1,2\sqrt{h_c(S)/\lambda_c(S)})$. Hence the selected quotient and its set give (1), with changed absolute constants. In particular at least one trial succeeds whenever the target class is nonempty.

The number of gap guesses is $O(1+\log(\Delta/L))$, polynomial in the graph's binary input length. Each has $O(1+\log n)$ budgets and a polynomial bound on $T$. Together with §4 and the primitive in §2, this proves deterministic polynomial bit complexity for the entire algorithm. No LP, SDP or unknown target is called at any point.
