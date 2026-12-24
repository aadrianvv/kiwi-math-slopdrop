# Fast spectral search for maximum induced expansion at fixed accuracy slack

We apply the [spectral peeling procedure](FAST-PEEL.md) to an unweighted graph. This algorithm compares against **actual induced expanders**, not arbitrary feasible objective values of a relaxation. It requires no LP or SDP solver. Its dependence on the number of vertices allows any fixed positive power of slack, with constants in the guarantee depending on that power. We do **not** claim strict near-linear time. The motivation is the spectral-method question of [Oveis Gharan–Rezaei, *Approximation Algorithms for Finding Maximum Induced Expanders*, arXiv:1511.02786v1 (2015), §6, p. 17](https://arxiv.org/pdf/1511.02786v1#page=17).

## 1. Theorem

Let $G=(V,E)$ be a simple unweighted graph, $n=|V|$, with maximum degree $\Delta\ge1$, and let $2\le s\le n$ be an integer. Put
$$
 \lambda(S)=\lambda_2(L_{G[S]}),\qquad
 h(S)=|E(S,V\setminus S)|/|S| ,
$$
where the positive unnormalized Laplacian on the coordinates of $S$ counts only internal edges. If some connected component has size at least $s$, define
$$
 R_*=\max_{|S|\ge s,\ \lambda(S)>0}
    \frac{\lambda(S)}{\Delta}
      \exp\!\left(-5000\sqrt{h(S)/\lambda(S)}\right).
$$
This quantity is for stating the guarantee, not an input needed by the algorithm.

**Theorem.** Fix $0<\eta<1$ and $c>0$. With probability at least $1-n^{-c}$ the following spectral algorithm returns a set $B$ satisfying
$$
 |B|\ge\max(2,3s/8),\qquad
 \lambda(B)\ge b_\eta
    \frac{\Delta R_*}{(1+\log(n/s))^2}                            \tag{1}
$$
and uses time at most
$$
 O_{\eta,c}\!\left(\Delta n^{1+\eta}
     (1+\log n)^{O(1)}
     \min\{1+\Delta n^2,1+1/R_*\}^{O(1)}\right).                  \tag{2}
$$
Here the polynomial exponents are absolute; the positive gap constant $b_\eta$ may depend on $\eta$ but not on the graph. Time uses random access with bit costs as in the peeling theorem. An explicit failure on an exceptional run is allowed. Without any large connected component the optimum is zero, detected directly.

In particular, on $\Delta$-regular graphs with actual optimum $\Lambda_s=\max_{|S|\ge s}\lambda(S)\ge\kappa\Delta$, for any fixed $\kappa>0$, this gives the induced size fraction $3s/8$ and gap $\Omega_{\eta,\kappa}(\Lambda_s/(1+\log(n/s))^2)$ in $O_{\eta,\kappa,c}(|E|n^\eta(1+\log n)^{O(1)})$ time. This follows from $h(S)\le\Delta$. The exponent allowance $\eta$ is fixed before the constants are chosen; one cannot simply substitute a sequence $\eta\to0$ with uniform constants.

**Exact comparison.** [Their Theorem 1.4, p. 6](https://arxiv.org/pdf/1511.02786v1#page=6), is a polynomial-time guarantee for **any feasible SDP 1 witness**, using its objective $\lambda$, with loss $\exp(O(\Delta/\lambda))$ and a squared logarithm. [Theorem 1.6, p. 7](https://arxiv.org/pdf/1511.02786v1#page=7) uses SDP 2 and a supplied upper bound $h^*$ on outside expansion in their specified range. Here the competitor is an actual induced set, the degree-to-gap ratio affects runtime as in (2), and the algorithm is randomized. The squared logarithm is regularized near $\delta=s/n=1$. Thus this addresses a fast spectral version of the **optimum-relative** comparison, not the literal rounding statement with arbitrary fractional data as input. Nor does it give a polynomial replacement for the exponential dependence on $\Delta/\Lambda_s$ or solve the separate dense-graph question from §6. In the local primitive, obtaining a large **induced** spectral candidate is material: compare the distinction between that output of repeated Laplacian eigenvector removal and the weaker balanced-cut certificate in [Orecchia–Sachdeva–Vishnoi, arXiv:1111.1491, p. 15](https://arxiv.org/pdf/1111.1491#page=15). No strict near-linear balanced-separator result is claimed here.

## 2. Trial and local search

Let $d$ be the least power of two at least $\Delta$. Work with dyadic trials $0<\lambda\le H\le d$. For now assume a target $S$ exists with
$$
 |S|\ge s,\quad \lambda(S)\ge\lambda,\quad h(S)\le H .             \tag{3}
$$
It is not supplied to the algorithm. Define the explicit integer and dyadic parameters
$$
 \begin{split}
 J&=10^{18}(1+\lceil\log_2(n/s)\rceil),\qquad
 W=\lceil1024\sqrt{H/\lambda}\rceil,\\
 \tau&=\text{largest power of two at most }\quad
            \frac{\lambda}{2^{100}d J^2\,2^{2W}} .
 \end{split}                                                      \tag{4}
$$
Only trials with $\tau\ge1/(d n^2)$ need be executed, as explained in §6. Thus all calls to the peeling theorem have global parameter $N=(2n)^4$ large enough for all its input bounds.

We record the local procedure used at a window $U\subseteq V$ with arbitrary prescribed masses $a_i\ge0$. Either the procedure returns a set of size at least $\max(2,3s/8)$ and gap at least $a_\eta \tau d$, where $a_\eta$ is the constant of the peeling theorem, or it returns a partition of $U$ into cells of size strictly below $3s/4$ with a map
$$
 \Phi_i=v_i e_{\mathrm{cell}(i)},\quad 0\le v_i\le1,\qquad
 \sum_{i:v_i=1}a_i\ge\frac12\sum_{i\in U}a_i,\qquad
 E_U(\Phi)\le C_0\tau d J^2 |U|,\quad C_0=96\cdot10^{22}.        \tag{5}
$$
Here labels are orthonormal and $E_U$ is the internal squared-difference energy. All uses of a returned spectral candidate are on the correctness event of the peeling calls. If one of the calls reports an explicit failure the entire run may report failure.

For clarity the construction is recalled. Recursively split each current node $A$ of size $m\ge3s/4$. Such a node has $m\ge2$. Apply the peeling theorem and its scalar-output §8. A spectral candidate has size at least $\max(2,m/2)$ and is immediately returned. Otherwise the centered scalar $u$ has
$$
 \#\{i:u_i\ge b\},\ \#\{i:u_i\le-b\}\ge10^{-18}m,\qquad
 E_A(u)\le10^8\tau d m,\qquad b=10^{-7}.
$$
Cut at $\xi\in(-b,b)$ and give each vertex local margin $\min(1,|u_i-\xi|/r)$ with $r=b/(8J)$. Use the two local side labels with these coefficients. A uniform threshold has expected prescribed mass with margin below one at most $(r/b)\sum_{i\in A}a_i$. For an edge difference $D=|u_i-u_j|$, a squared same-side contribution is at most $D^2/r^2$ and vanishes unless the threshold is within $r$ of an endpoint, an event of probability at most $2r/b$. A separated contribution is at most $2\min(1,D^2/r^2)$ with probability at most $D/(2b)$. Hence expected local energy is at most $3E_A(u)/(br)$. Choose a threshold attaining at most four times both these bounds.

Each path has at most $J$ splits since its sizes decrease by a factor at most $1-10^{-18}$ and $n\exp(-10^{-18} J)<3s/4$. Use the minimum of the local margins and one on each path to get $v_i$. Margin loss is at most $4Jr/b=1/2$ of the prescribed mass. For two vertices in different cells, their final squared distance is at most the local contribution at their first separation. For two in the same cell, the squared difference of their minima is at most the sum of squared differences of the local margins on their common path. Thus the total is bounded by the sum of local energies, at most $96\cdot10^8 b^{-2}\tau d J^2 |U|$, as in (5). If $U$ was already small use a single unit label.

**Fast threshold selection.** Sort the scalar breakpoints $u_i-r,u_i,u_i+r$ within $(-b,b)$. On an open interval between consecutive breakpoints the deficient mass is constant and each edge contributes a sum of squares of affine functions of $\xi$. Each edge has at most six internal breakpoints. Sweep the sorted events, updating the mass and the three coefficients of the total quadratic only when a vertex changes formula. Its incident edges suffice; updates at simultaneous events are batched. Compute the quadratic's mean on each interval exactly. Weighting intervals by length, Markov's inequality and the union bound give an interval meeting both fourfold bounds for its mass and mean energy; a zero expectation forces the corresponding nonnegative quantity to vanish. Its midpoint works by convexity. This takes $O(dm(1+\log n))$ operations up to arithmetic costs. At any node the common scalar denominator from the peeling procedure and the constants $r,b$ give a single polynomial-bit denominator for breakpoints, polynomial coefficients, means and margins (polynomial in $1+\log N$). For a quadratic $A\xi^2+B\xi+C$ on $(l,u)$ use $A(l^2+lu+u^2)/3+B(l+u)/2+C$ for its mean. There is no need to accumulate products of different interval lengths. The prescribed masses in the application are dyadic with bit lengths controlled in §5. When taking a minimum on a path, keep the selected rational value rather than multiplying all the denominators.

## 3. Scalar weights and diffusion

Start each trial with $p_i=1$ and keep all $p_i$ positive. They are algorithmic weights, not SDP row sums. Put $P=\sum_i p_i$ and set
$$
 \varepsilon=\lambda/(2^{20}d).
$$
Unless a qualifying candidate is returned, we shall make a rational update $\widehat p_i$ such that
$$
 \sum_i\widehat p_i\le(1-\lambda/(1024d))P,\qquad
 \sum_{i\in S}\log(\widehat p_i/p_i)\ge0
                     \quad\text{for every target (3)}.            \tag{6}
$$

On each edge compute $z_{ij}=(p_j-p_i)/(p_i+p_j)$ and round to a multiple $z'_{ij}$ of $\varepsilon$ in $[-1,1]$ with error at most $\varepsilon$, using opposite signs at the two ends. Define
$$
 D_i=\sum_{j\sim i} z_{ij},\quad D'_i=\sum_{j\sim i} z'_{ij},\quad
 I=\sum_{ij\in E}\frac{(p_i-p_j)^2}{p_i+p_j}=-\sum_i p_iD_i,
 \qquad I'=-\sum_i p_iD'_i.
$$
Use only $D'_i,I'$ for arithmetic; $|D'_i-D_i|\le\varepsilon d$ and $|I'-I|\le\varepsilon dP$. In particular there is no sum of unrelated full-precision edge denominators. Weighted Cauchy–Schwarz gives $\sum_i p_iD_i^2\le d I$. Since $|D_i|,|D'_i|\le d$, it follows that
$$
 \sum_i p_i(D'_i)^2\le d I'+3\varepsilon d^2P.
$$

**Diffusion branch** ($I'\ge9HP$). Set $t_i=D'_i/(2d)$ and
$$
 \widehat p_i=p_i(1+H/d)(1+t_i+t_i^2).
$$
Then
$$
 \sum_i\widehat p_i\le(1+H/d)(P-I'/(4d)+3\varepsilon P/4)
               \le(1+H/d)(1-2H/d)P\le(1-H/d)P.
$$
Here $H\le d/9$ in this branch. The signed contributions of internal edges of any $S$ cancel, so $\sum_{i\in S}D'_i\ge-h(S)|S|$. As $\log(1+t+t^2)\ge t$ for $|t|\le1/2$ and $\log(1+H/d)\ge H/(2d)$, this also proves the product inequality in (6).

## 4. Spectral update

In the other branch $I<10HP$. Set
$$
 \ell(v)=j+v/2^j-1,\quad j=\lfloor\log_2 v\rfloor,\qquad
 \theta_{i,a}=(1-|\ell(p_i)-aW|/W)_+,\quad a\in\mathbb Z .
$$
For $u\ge v>0$,
$$
 v(\ell(u)-\ell(v))^2\le4v\log^2(u/v)
        \le4(u-v)^2/u\le8(u-v)^2/(u+v).
$$
This follows from the derivative bound $2/v$ on the linear pieces and $\log r\le(r-1)/\sqrt r$ for $r\ge1$. Write $x_{ij}=\min(p_i,p_j)$ for an edge. At most four tent differences are nonzero on an edge and each is bounded by $|\ell(p_i)-\ell(p_j)|/W$. Hence
$$
 \sum_{ij\in E} x_{ij}\sum_a(\theta_{i,a}-\theta_{j,a})^2\le32 I/W^2 .
$$

Assign each vertex to a window $U_a=\{i:\theta_{i,a}>0\}$ with coefficient at least $1/2$. Run §2 on each nonempty window with mass $p_i$ on its assigned vertices and zero elsewhere. On any spectral candidate output it and terminate. Otherwise take the orthogonal direct sum
$$
 X_i=(\theta_{i,a}\Phi_i^a)_a ,
$$
where local maps are zero off their windows. These have nonnegative coordinates, $\|X_i\|^2\le1$ since tents sum to one, and $\sum_i p_i\|X_i\|^2\ge P/8$ by (5) and assignment. Within a window the dyadic integer levels differ by at most $2W$, so $\sum_a |U_a|\max_{i\in U_a}p_i\le 2^{2W+2}P$, each vertex counted at most twice. The product inequality $\|uF-vG\|^2\le2(u-v)^2+2\min(u,v)^2\|F-G\|^2$ for nonnegative scalars and vectors in the unit ball charges the second term only on internal edges of each window. By (4),(5),
$$
 \sum_{ij\in E}x_{ij}\|X_i-X_j\|^2
 \le64 I/W^2+2 C_0\tau d J^2 2^{2W+2}P
 \le (640/2^{20}+8 C_0/2^{100})\lambda P .                       \tag{7}
$$

Charge each edge to its endpoint of smaller $p$, breaking ties deterministically. Before charging, round its squared distance **up** to a multiple of $\varepsilon$ and call the sum charged to $i$ by this rule $v_i$. Also round $\|X_i\|^2$ **down** to a multiple of $\varepsilon$, obtaining $u_i$. Since the distances squared are at most two, $0\le v_i\le2d$, $0\le u_i\le1$. Equation (7) and rounding give
$$
 \sum_i p_i v_i \le (641/2^{20}+8 C_0/2^{100})\lambda P
            \le\lambda P/512,\qquad
 \sum_i p_i u_i\ge P/9 .
$$
For any target $S$ every internal edge has been charged somewhere in $S$, and extra exterior charges are nonnegative. Each coordinate of $X$ is supported on a single cell of size below $3s/4$. Cauchy–Schwarz on its sum over $S$ thus gives
$$
 \sum_{i\in S}v_i\ge E_S(X)\ge
 \lambda\sum_{i\in S}\|X_i-\bar X_S\|^2\ge
 \frac{\lambda}{4}\sum_{i\in S}\|X_i\|^2\ge
 \frac{\lambda}{4}\sum_{i\in S}u_i .                              \tag{8}
$$

Use $\widehat p_i=p_i(1+a_i-b_i)$ with $a_i=v_i/(4d)\le1/2$, $b_i=\lambda u_i/(64d)\le1/64$. The weighted bounds above yield
$$
 \sum_i\widehat p_i
 \le P+\lambda P/(2048d)-\lambda P/(576d)
 \le(1-\lambda/(1024d))P.
$$
As $\log(1+a_i-b_i)\ge\log(1+a_i)+\log(1-b_i)\ge a_i/2-2b_i$, (8) proves the product inequality in (6). Distances are evaluated from at most two window coordinates per vertex. The edge rounding just described prevents denominator growth even when margins originate at different nodes.

## 5. Stopping and accounting for a trial

After either update round each $\widehat p_i$ **upward** to a dyadic number within a factor $1+\lambda/(2048d)$. This is achieved by rounding upward to a multiple of $2^{j-b'}$, where $j=\lfloor\log_2\widehat p_i\rfloor$ and $b'=\lceil\log_2(2048d/\lambda)\rceil$. All weights remain positive. By (6) each update reduces $P$ by a factor at most $1-\lambda/(2048d)$ and does not decrease the product over any target. If (3) holds, arithmetic–geometric mean therefore forces $P\ge |S|\ge s$. But after
$$
 T_0=\left\lceil4096(d/\lambda)(1+\lceil\log_2(n/s)\rceil)\right\rceil
$$
such updates $P\le n\exp(-T_0\lambda/(2048d))<s$. Hence a qualifying candidate must already have been returned. If the loop reaches its cutoff without success, end this trial and proceed to the next one. A trial need not fail when (3) is false.

Each rounded update changes every individual weight by a factor between $1/2$ and $4$, so all exponents are $O(T_0)$ in absolute value. Thus the rounded weights, their sums, the globally rounded diffusion and edge charges and the comparisons have bit lengths polynomial in $1+\log n$ and $d/\lambda\le1/\tau$. Computing one ratio before edgewise rounding incurs only the lengths of that edge's data. The tent values require dyadic scaling and rational division by $W$; final cell labels use vertex and window indices, not dense coordinate arrays. Enumerate the at most two nonzero windows per vertex by integer division, without scanning a range of length $W$. Grouping, sorting, and building induced adjacency lists at a node cost at most $O(d m(1+\log n))$ operations for a node of size $m$ (mark current membership with timestamps or use dictionaries). The sweep in §2 has the same operation bound. This avoids an $n$-vertex scan for every small node.

Per recursion depth, sizes sum to at most $2n$ including all windows, since each vertex enters at most two initial windows and only one descendant per window per depth. Thus $\sum m^{1+\eta}\le2 n^{1+\eta}$ there. There are at most $J$ splitting depths, and each trial uses at most $T_0$ updates plus one possible final search. The peeling theorem and the preceding bit bounds give a per-trial bound
$$
 O_{\eta,c}\!\left(d n^{1+\eta}(1+\log n)^{O(1)}
                          (1/\tau)^{O(1)}\right).
$$
Fresh randomness is used for every call. On the parameter grids below the number of calls is polynomial even over all trials (each forest has fewer than $4n$ nodes, $T_0=O(d n^2(1+\log n))$ on executed trials, and there are $O((1+\log n)^2)$ trials). Taking the failure exponent of the peeling theorem large enough in terms of $c$ and applying the conditional union bound yields overall error probability at most $n^{-c}$. The correctness and stopping analysis is on the complementary event.

## 6. Unknown target and total runtime

First test for a connected component of size at least $s$. If none exists return the whole vertex set, since no such induced set is connected. Otherwise store one such component $C$ as a fallback. Its induced gap is at least $1/n^2$ by telescoping between a minimum and maximum of a centered unit vector. Likewise any target with positive gap has $1/n^2\le\lambda(S)\le2\Delta$.

Take trials $\lambda=d\,2^{-j}$ for integers $0\le j\le\lceil\log_2(d n^2)\rceil+1$, and $H=d\,2^{-i}$ with $0\le i\le j$. Sort them by decreasing $\tau$ from (4). It suffices to store the exponent $j+\lceil\log_2(2^{100}J^2)\rceil+2W$ of $1/\tau$; no gigantic power of two is formed. Process in this order until the first success. If the first unexecuted trial with $\tau<1/(d n^2)$ is reached, return $C$ immediately instead.

For every positive-gap $S$ of size at least $s$ there is a trial with
$$
 \lambda(S)/2\le\lambda\le\lambda(S),\qquad
 \max(\lambda,h(S))\le H\le2\max(\lambda,h(S)).
$$
Indeed if $\lambda(S)>d$ take $\lambda=d$ and otherwise use the dyadic grid. For this trial $W\le1+1024\max(\sqrt{2},2\sqrt{h(S)/\lambda(S)})$. Thus for an absolute $c_1>0$ its value $\tau_S$ satisfies
$$
 \tau_S\ge\frac{c_1}{(1+\log(n/s))^2}\,
   \frac{\lambda(S)}{\Delta}
       \exp\!\left(-5000\sqrt{h(S)/\lambda(S)}\right)
$$
by $d\le2\Delta$, the dyadic factor of at most two, and $4096\log 2<5000$. For a set attaining $R_*$, the algorithm must terminate at or before this trial on the correctness event. Every earlier successful trial yields a gap at least $a_\eta d\tau_S$. If the fallback occurs by then, its gap is at least $1/n^2>d\tau_S$. This proves (1).

All executed trials before this stopping time have $1/\tau\le d n^2$ and $1/\tau\le c_1^{-1}(1+\log(n/s))^2/R_*$. The per-trial bound in §5 and the logarithmic grid sizes give (2), completing the proof. Even on an exceptional run the fixed grid and cutoffs give a worst-case polynomial bound in $n$.
