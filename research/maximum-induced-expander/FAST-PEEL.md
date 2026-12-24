# A spectral peeling procedure with subpower runtime slack

This note proves a local algorithmic primitive. Its input is a graph and a threshold, not an SDP solution. The application to maximum induced expansion is separate. For every fixed exponent allowance $\eta>0$ the constants in the approximation may depend on $\eta$; this is **not** a bound of the form $O(m\,\mathrm{polylog}\,m)$ at a fixed absolute approximation constant.

## 1. Output, runtime and conventions

Fix $0<\eta<1$. Given a simple unweighted graph on $m\ge2$ vertices in adjacency-list or edge-list form, use an integer power of two $d\ge1$ bounding its maximum degree, a dyadic threshold $\tau=2^{-g}$, $g\ge0$, and a global parameter $N\ge\max(4,m,d,1/\tau)$. Let $L_B$ be the positive unnormalized Laplacian on the coordinates of an induced graph $G[B]$; external edges are ignored. Write $E_B(f)$ for the sum of squared differences over its edges, each edge counted once. Vector energies use squared Euclidean distances.

**Theorem.** There exist $a_\eta>0$ and a randomized algorithm with the following two possible successful outputs:
* a set $B$ of size at least $\max(2,m/2)$ with $\lambda_2(L_B)\ge a_\eta\tau d$;
* a map $G_i$ of the original vertices to a Euclidean space, given by its list of nonzero coordinates, with
$$
 \max_i\|G_i\|^2\le17/16,\qquad
 \sum_i\|G_i-\bar G\|^2\ge m/10,\qquad
 E(G)\le110\tau d m .                                             \tag{1}
$$

For any fixed $c>0$, the probability of a wrong output or of an explicit failure is at most $N^{-c}$. The running time, including all cutoffs and restarts, is
$$
 O_{\eta,c}\!\left(d\,m^{1+\eta}\,
          \tau^{-O(1)}(1+\log N)^{O(1)}\right)                     \tag{2}
$$
on a random-access machine with bit costs for arithmetic and memory words (equivalently, with polynomial overhead in word lengths). The polynomial exponents in $1/\tau$ and the logarithm may be taken absolute. Real arithmetic, an eigenvector oracle, and an exact matrix exponential are not required. One can replace an output map by a centered balanced scalar as in §8. The [finite diagnostic](check-fast-peel.py) illustrates the integer arithmetic and rejection laws; it is not a proof of the asymptotic guarantee.

The main issue is the cost of finding many localized low-energy functions under **adaptive deletions**. We maintain sparse samples of columns of several walk powers, but never let their estimates choose the next deletion directly. Exact rejection sampling from a distribution specified independently of the sketches implements this distinction.

## 2. A deterministic peeling criterion

Start with all vertices active, with loads zero. At a step the active set $B$ consists of the vertices with current load below one. While $|B|\ge m/2$ we either output $B$ as the spectral candidate, or append a coordinate $f$ supported on $B$ with
$$
 \begin{gathered}
 1/8\le\|f\|_\infty\le1/4,\qquad E_B(f)\le10\tau d\|f\|_2^2,\\
 \frac1m\left(\sum_i f_i\right)^2\le10^{-4}\|f\|_2^2 .             \tag{3}
 \end{gathered}
$$
Increase every load by $f_i^2$, deleting vertices that become inactive. Handle $m=2$ directly by testing the pair and, if needed, using the map $(-1,1)$ when its edge energy obeys (1). Equivalently, for a present edge output the pair if its gap $2\ge\tau d$, otherwise use that map; for an absent edge use the map. For $m\ge3$ the loop condition guarantees at least two active vertices.

Each load is at most $M=17/16$ and each appended coordinate increases total load by at least $1/64$. There are at most $68m$ such steps. If the loop ends without a spectral candidate, let $F_i=(f_{ij})_j$ collect the coordinates over steps and let $q_{i,j}$ be the load after step $j$. Put $Q=\sum_i\|F_i\|^2\in[m/2,Mm]$ and
$$
 G_i=((1-q_{i,j-1})_+ f_{ij})_j .
$$
Then $\|G_i\|^2\le\|F_i\|^2\le M$ and left-endpoint sums give $\langle G_i,F_i\rangle\ge\int_0^{\|F_i\|^2}(1-u)_+du\ge\|F_i\|^2/(2M)$. By (3), $m\|\bar F\|^2\le10^{-4}Q$; also $m\|\bar G\|^2\le Q$. Hence
$$
 \sum_i\langle G_i-\bar G,F_i\rangle\ge (1/(2M)-.01)Q,
$$
and Cauchy–Schwarz gives variance at least $(1/(2M)-.01)^2Q\ge m/10$.

For two vertices $i,j$ write $D_{ij}$ for the sum of squared coordinate differences over steps when both were active. This is a common prefix. At the end of every part of that prefix the load difference is at most $2\sqrt M\sqrt{D_{ij}}$, by Cauchy–Schwarz. Within the prefix the difference of a tapered coordinate is bounded by the untapered difference in absolute value plus $2\sqrt M\sqrt{D_{ij}}$ times the absolute coordinate at the second vertex. If the first vertex became inactive earlier (relabel if necessary), the same bound without the first term applies afterwards because the remaining taper can only decrease. Thus
$$
 \|G_i-G_j\|^2\le(1+2M)^2 D_{ij}\le10D_{ij}.
$$
Summing charges each edge only while both vertices are active, so $E(G)\le100\tau d Q\le110\tau d m$. This gives (1) and uses no boundary cost at deleted vertices.

## 3. Times, scales and accurate local rows

Fix a rational constant $0<\sigma<\eta/8$ and put
$$
 \rho=2^{-\lceil\sigma\log_2 m\rceil},\quad
 R=\lceil8/\sigma\rceil,\quad
 t_0=100\lceil\log_2 m\rceil/\tau,\quad
 t_j=2^j t_0\ (0\le j\le R),\quad T=t_R .
$$
Set $a_\eta=\sigma/(4000\cdot 2^R)$, with the choice of $\sigma$ fixed as a function of $\eta$. Let $K$ be the largest power of two at most $10^{-5}\rho m$. We can and do take $m$ large enough in terms only of $\sigma$ that $K\ge1$, $\rho^{1/4}/2\ge10\rho$, and $m\ge100$. For bounded smaller $m\ge3$ use (3) by direct rational elimination on the centered active subspace: either $L_B-\tau d I$ tests positive semidefinite there and $B$ is returned, or rescale a rational negative direction to maximum absolute entry $1/4$ and append it. Congruence, rational pivots and back substitution on bounded-size matrices have polynomial bit sizes in $\log N$; the number of these operations may depend on $\eta$. The constants in (2) include this case.

At an active step use the $m\times m$ matrix $P=I-L/(2d)$ where $L$ is the induced active Laplacian extended by zero on deleted coordinates. Deleted vertices are isolated, not made absorbing neighbors of surviving vertices. The matrix is symmetric, stochastic, nonnegative and positive semidefinite. For a centered unit eigenvector on $B$ of Laplacian eigenvalue $\mu$ it acts by $1-\mu/(2d)$. For any vector $u$ on $B$, and $t\ge t_0$,
$$
 E_B(P^t u)\le\tau d\|P^t u\|^2+\tau d\,m^{-80}\|u\|^2 .            \tag{4}
$$
Indeed on eigenvalues $\mu>\tau d$ the energy multiplier is at most $d\,(\mu/d)\exp(-t\mu/d)\le d\tau\exp(-t\tau)$, using $t\tau\ge1$.

At this particular snapshot let
$$
 M_j=\max_{i,v\in B}P^{t_j}_{iv}.
$$
The maximum is attained on the diagonal by positive semidefiniteness. It is in $[1/m,1]$, is nonincreasing, and $M_{j+1}=\max_{i\in B}\sum_v(P^{t_j}_{iv})^2$. For at least one $0\le j<R$,
$$
 M_{j+1}\ge \rho^{1/4}M_j ;
$$
otherwise $M_R<\rho^{R/4}\le m^{-2}$. Take the largest power of two $k\le1/M_j$. If $k\le K$, every entry of the active rows at this time is at most $1/k$, and some active row has score
$$
 \frac1k\sum_v\chi(k P^{t_j}_{iv})\ge\rho^{1/4}/2,\qquad
             \chi(u)=\min(1,u^2)\quad(u\ge0).                     \tag{5}
$$
This follows since at the maximizing row the score is exactly $k M_{j+1}$. If instead $k>K$, then $M_R\le1/K$. This dichotomy is only for analysis; the algorithm does not compute $M_j$.

Let $r$ be a power of two between $C_c\lceil\log_2 N\rceil$ and twice that quantity, with $C_c$ a sufficiently large constant. At each scale $k=1,2,4,\ldots,K$ let $h=h_k$ be a power of two satisfying
$$
 \frac{\rho\tau}{2\cdot10^4 k r T}<h\le
       \frac{\rho\tau}{10^4 k r T}.                               \tag{6}
$$
For active $i$ define its **canonical row** $u_i=u_{i,j,k}$ by starting at $e_i$, multiplying by the current $P$ exactly $t_j$ times and flooring each entry to a multiple of $h$ after each multiplication. We identify the resulting column with a row since the true power is symmetric. It is nonnegative, supported on the active set, bounded by the true row, with sum at most one, at most $1/h$ nonzero entries and maximum entrywise error at most $Th$ by stochasticity. Its squared Euclidean error is at most $Th$, by multiplying the maximum error by the sum of errors. In particular it can be computed from scratch on sparse lists in $O(dT/h)$ operations up to logarithmic factors. Its canonical score
$$
 s_i=\frac1k\sum_v\chi(k u_i(v))
$$
lies in $[0,1]$ and differs from the exact-power score by at most $2kTh$, since $|\chi(x)-\chi(y)|\le |x-y|(x+y)$ for nonnegative $x,y$. The canonical row and score depend only on the current active set and the parameters, **not** on the deletion history or on stored approximations.

## 4. A reference algorithm using exact row sampling

At each step inspect scales in increasing order and within each scale the fixed list $j=0,\ldots,R-1$. At each inspected pair draw one index $i$ from the active vertices, with probabilities proportional to
$$
 q_i^*=\max(s_i,\rho)^r.                                          \tag{7}
$$
A fresh conditional draw is used at every request. Efficient implementation follows below. Recompute the selected canonical row and test
$$
 s_i\ge\rho,\qquad \|u_i\|_\infty\le1/k .                          \tag{8}
$$
At the first success append this row multiplied by a power of two so the maximum is in $(1/8,1/4]$. Then restart the inspection at scale one for the next step. If the pair in (5) exists, it has $\max s_i\ge5\rho$ and every row obeys the maximum test. At that pair the chance (8) fails is at most $m/5^r$. Therefore except for this error probability, a scan with no success implies $M_R\le1/K$.

Every accepted row at any pair, not only a pair from (5), has $\|u_i\|^2\ge\rho/k$ since $s_i\le k\|u_i\|^2$. Its squared sum divided by $m\|u_i\|^2$ is at most $k/(m\rho)\le10^{-5}$. Writing $v=P^{t_j}e_i$, (4) gives
$$
 E_B(u_i)\le 2\tau d(\|v\|^2+m^{-80})+4d\,Th
          \le 10\tau d\|u_i\|^2 ,
$$
by $\|v\|^2\le2\|u_i\|^2+2Th$ and (6). Thus (3) holds after scaling. The scale factor is at least $k/8$, so every such coordinate increases total load by at least $\rho k/64$. In particular the sum of the scales of all successful sparse steps is at most $68m/\rho$.

### The diffuse branch

When a scan finds no sparse row, use independent fresh uniform signs $\epsilon$ on active vertices, computing
$$
 g=P^T\epsilon-\bar\epsilon_B{\bf1}_B
$$
on the active coordinates. Require both
$$
 \|g\|^2\ge\rho/4,\qquad
 \|g\|_\infty^2\le100\lceil\log_2 N\rceil/K .                      \tag{9}
$$
If $M_R\le1/K$, each centered row of $P^T$ on $B$ has squared norm at most $1/K$ by stochasticity and the entry bound. By the sign tail bound and a union bound, the maximum test then fails with probability at most $2m\exp(-50\lceil\log_2 N\rceil)$. If $\lambda_2(L_B)<a_\eta\tau d$, a centered unit eigenvector gives
$$
 \mathbb E\|g\|^2\ge (1-a_\eta\tau/2)^{2T}\ge\rho^{1/2}
$$
by the displayed choices of $a_\eta,T$ and $\log(1-x)\ge-2x$ for $0\le x\le1/2$. Also $\mathbb E\|g\|^4\le3(\mathbb E\|g\|^2)^2$ by the sign fourth moment and Cauchy–Schwarz. Thus (9) holds with probability bounded below by an absolute constant whenever both hypotheses hold, by Paley–Zygmund. Try $O_c(\log N)$ independent times. If none pass, return $B$ as a spectral candidate. Conditional on no preceding sparse-detection error, the chance of a false gap claim here is at most $N^{-c-10}$ by choosing the constant large enough.

On the first pass of (9) floor each entry of $g$ on $B$ to a multiple of a dyadic mesh in $(\tau m^{-20}/2,\tau m^{-20}]$ and call the result $g'$. Then $\|g-g'\|^2\le\tau^2m^{-39}$, $\|g'\|^2\ge\rho/8$, and $\|g'\|_\infty^2\le400\lceil\log_2 N\rceil/K$. The leakage ratio in (3) is at most $\|g-g'\|^2/\|g'\|^2$, and (4) with the centered initial signs of squared norm at most $m$ gives (3) by the same perturbation estimate as for a sparse row. Scale by a power of two into the same maximum range and append. The load gain is at least an absolute constant times $K\rho/(1+\log N)$. Hence at most $O(\rho^{-2}(1+\log N))$ diffuse successes occur, since $K\ge10^{-5}\rho m/2$. The cost of computing each unrounded $g$ exactly is $O(mdT)$ arithmetic operations with bit lengths $O(T\log(2d)+\log m)$, from the common denominator $|B|(2d)^T$. This accounts for all dense scans and sign trials.

These step and load bounds hold even on paths with unlucky samples; a false terminal report can only shorten the procedure. All appended coordinates have a common dyadic denominator with polynomially many bits in $\log N$: (6) and the diffuse mesh have this property and the dyadic rescalings have exponents $O(1+\log m)$ from the norm lower bounds. Loads, tapering and the representation of $G$ have the same bit property. It remains to implement (7) without computing all rows.

## 5. Hysteresis under deletions

We first describe deterministic matrices for **all** columns, only for the analysis. Fix a scale $k$ with its grid $h$. At each new snapshot of the active graph (including the initial one) maintain $D_0=I$, then for $\ell=1,\ldots,T$ compute
$$
 V_\ell=P D_{\ell-1},\qquad D_\ell=\mathcal H_h(V_\ell,D_\ell^{\rm old})
$$
entrywise. Given new input $v\ge0$ and old grid value $u$, keep $u$ if
$$
 \max(0,v-2h)\le u\le v ,
$$
and otherwise set it to the multiple of $h$ in this interval closest to the old value $u$. This means rounding upward to $h\lceil(v-2h)/h\rceil$ when $u<v-2h$, and downward to $h\lfloor v/h\rfloor$ when $u>v$. The initial old values are zero for all positive levels. This is a rule on completed snapshots, **not** on intermediate partial sums in a multiplication.

The matrices $D_\ell$ are nonnegative and entrywise at most $P^\ell$ at the current snapshot, hence all their row and column sums are at most one. Their entrywise errors are at most $2\ell h$ by induction, and each row has at most $1/h$ nonzero entries. They need not be symmetric. Since every true row is approximated and row sums are at most one, for every active row $i$,
$$
 \left|\,\frac1k\sum_v\chi(kD_{t_j}(i,v))-s_i\,\right|\le6 k T h     \tag{10}
$$
by comparing both quantities to the true power in (5). The stored matrices do not define the canonical rows used for decisions.

Use total variation over snapshots in the entrywise sum norm $\|A\|_\Sigma=\sum_{i,j}|A_{ij}|$, including initialization from zero for $P$ and positive matrix levels. Every scalar output of $\mathcal H_h$ has variation at most that of its input. After an upward change the lag $v-u_{\rm new}$ lies in $(h,2h]$; after a downward change it lies in $[0,h)$. For each maximal run of actual changes in the same direction, the absolute displacement of the output from just after the previous run (or initialization) through this run's last change is thus at most the absolute displacement of the input between those instants. This also covers arbitrarily many intervening no-change instants. Summing proves the variation bound.

Every deletion of an edge changes at most four matrix entries of $P$ by $1/(2d)$, and at most $md/2$ edges can be deleted. Thus $\mathrm{TV}(P)\le2m$, including initialization. For a difference between two snapshots, decompose
$$
 V_\ell^{\rm new}-V_\ell^{\rm old}
 =(P^{\rm new}-P^{\rm old})D_{\ell-1}^{\rm old}
     +P^{\rm new}(D_{\ell-1}^{\rm new}-D_{\ell-1}^{\rm old}).
$$
Right multiplication by a nonnegative matrix with row sums at most one contracts the entrywise sum norm, as does left multiplication by a nonnegative column-stochastic matrix. Set the pre-initial $P$ and all positive levels to zero with $D_0$ unchanged. Consequently
$$
 \mathrm{TV}(D_\ell)\le\mathrm{TV}(V_\ell)
 \le2m+\mathrm{TV}(D_{\ell-1})\le 2m\ell.
$$
Every nonzero change of $D_\ell$ costs at least $h$ in variation. Thus the number of changed entries over all levels and snapshots is $O(mT^2/h)$.

Here are implementation details for this full simulation and for any restriction to sampled columns. Keep ordered sparse dictionaries of the entries of $V_\ell,D_\ell$ in each row. The former are maintained **exactly**, not rounded or discarded when smaller than $h$. They too are sparse: each row is a combination of at most $d+1$ rows of the preceding grid matrix (with $D_0$ treated separately). For every changed entry of $P$ scan the corresponding **old** row of $D_{\ell-1}$ for the first term. For each changed entry of $D_{\ell-1}$ scan the at most $d+1$ relevant nonzero entries of $P^{\rm new}$ for the second term. Old entries can be retained by keeping a change list or making persistent dictionary updates. Aggregate both terms at each touched entry before evaluating the new grid value; untouched entries need no work. Initialization uses the same rules. Exact products and sums in $V_\ell$ lie on the grid $h/(2d)$, so repeated updates cause no growth of denominators. All dictionary operations have logarithmic overhead. For the full matrices the first term takes $O(mdT/h)$ entry visits over all deletions and initialization, and the second $O(mdT^2/h)$ by the variation bound. The same order covers all touched entries. It is sufficient to scan changes and maintain lists; one must not inspect all vertices after each update. There may be a per-snapshot, per-level fixed overhead and overhead for processing the list of changed graph edges, $O(mdT)$ in all using §2.

## 6. Sampled columns and canonical selection

For each scale choose $b_0$ independent samples, each including each column independently with probability $1/k$. Take $b_0$ a power of two of order $C_c'\rho^{-2}r^2(1+\log N)$ with a sufficiently large constant. Maintain the matrices of §5 only on these sampled columns, separately per sample. At every snapshot form estimates $\widehat s_i$ by averaging over the samples the quantities
$$
 \sum_{v\ {\rm sampled}}\chi(kD_{t_j}(i,v)).
$$
For a fixed deletion sequence the sampled simulations are exact restrictions of the deterministic full simulations, because the columns do not interact. For a fixed row, time and snapshot each summand is a bounded independent Bernoulli multiple, the expected sample total is the full statistic in (10), and the total variance of one sample is at most one: $\chi(u)\le\min(u,1)$ and the matrix row sums are at most one. Bernstein's inequality on the independent bounded terms of all samples, (6) and (10) therefore give
$$
                 |\widehat s_i-s_i|\le \rho/(2r)                  \tag{11}
$$
simultaneously with probability at least $1-N^{-c-10}$, by a union bound over all rows, inspected power levels, scales and snapshots of a fixed path. There are only polynomially many such choices, with constants depending on $\eta$; constants in the tail choices may absorb these. For example first bound deviations from the sample expectation by $\rho/(4r)$.

The expected work of the sampled simulations on a fixed path is also controlled. Each of the entry visits in the two difference terms of §5 belongs to a single column and occurs in a given simulation only if this column is sampled. This includes visits from initialization. By linearity of expectation, the expected number of these visits **per sample** is $O(md T^2/(hk))$, plus the $O(mdT)$ overhead independent of selected columns. This argument does not require the entry visits to be independent. Include sampling the initial column indicators by a scan of the $m$ indices per sample. One updates the relevant row means only at changed entries of the selected power levels and processes deactivations from the deletion lists. This costs the same bound to logarithmic factors.

For every pair $(j,k)$ maintain a tree of cumulative weights, zero at inactive vertices and otherwise equal to
$$
 \widehat q_i=\left(\max(\widehat s_i,\rho)+\rho/(2r)\right)^r .
$$
Maintain these weights by point updates to changed scores or to deactivated vertices. All estimated scores have common dyadic denominators of polynomial bit length in $\log N$ by (6), the dyadic sample counts and $\chi$; the same holds for weights, their sums and the canonical $q_i^*$ of (7) at a fixed scale. Indeed $r=O_c(\log N)$, and even the unaveraged sample totals are at most $m$. Under (11),
$$
 q_i^*\le\widehat q_i\le(1+1/r)^r q_i^*\le e\,q_i^*.
$$

Draw an active index proportionally to $\widehat q_i$ using this tree. Compute its canonical row and score from scratch as in §3 and accept it with probability $q_i^*/\widehat q_i$; otherwise repeat with independent coins. If inconsistent weights are ever detected, the implementation may abort this run. Under (11) each attempt succeeds with probability at least $1/e$, and the distribution of the accepted index is **exactly (7)** since the one-attempt probability of accepting index $i$ is $q_i^*/\sum_v\widehat q_v$. Only the accepted index and its canonical recomputation are used in (8) and thereafter. In particular there is no skip, tie-break, row decision or stopping test based on the estimated scores themselves. Exact rational sampling is implemented by drawing an integer uniformly below a given positive integer using fair bits and binary rejection from the next power of two, followed by a cumulative-sum search or a comparison. Each such integer draw takes an expected constant number of blocks of bits.

### Why the fixed-path estimates suffice under adaptive deletions

Consider an analytical reference simulation using the same column sketches but no runtime limits. At every request, if the estimates are good on the active rows for this request, it uses the rejection rule with unlimited retries. Otherwise it computes the exact weights from scratch on **all** active rows for this request and samples (7) directly. This reference need not be efficient. Even conditional on all sketch bits and the history so far, its next accepted decision has law (7) by the two rules and fresh sampling coins. Its diffuse sign trials also use fresh independent coins. The remaining decisions and computations on the active set use only these results and the canonical data. Thus, by induction, the path of requested pairs, accepted indices, vectors and deletions (not timings or rejected proposals) has a law independent of the sketches.

Condition on that reference path. Its list of deterministic matrices and all the relevant row statistics are now fixed, so the simultaneous accuracy bound (11) and expected simulation work above apply. On the good event, an actual run using the same proposals agrees with this path until any imposed cutoff; the expensive fallback that defines the reference is never needed. This coupling justifies both the accuracy and the accounting of sampled column visits. In particular it would not suffice to change the deletion order in response to approximate scores and apply a fixed-path union bound to that changed path.

## 7. Total work, cutoffs and error

Ignoring powers of $1+\log N$ and constants depending on $\eta,c$, the expected sketch work along that reference path is at most
$$
 O_{\eta,c}\big(md\,\rho^{-3}\,\tau^{-O(1)}
                      (1+\log N)^{O(1)}\big).
$$
Indeed sum the per-sample bound of §6 over the $O(\rho^{-2} r^2(1+\log N))$ samples and all logarithmically many scales, using $1/(hk)\le 2\cdot10^4 rT/(\rho\tau)$ and $T=O_\eta((1+\log N)/\tau)$. This expectation includes all simulations and score trees, but not any hypothetical exhaustive fallback.

With $O_c(\log N)$ attempts allowed per rejection draw and per uniform integer draw, the probability that these cutoffs are exceeded in good states is at most $N^{-c-10}$ after a union bound and suitable constants. The number of requests is polynomial by §2, independently of rejected proposals. In a scan ending at sparse scale $k$, the sum of inspected scales is at most $2Rk$ including repeats for times; a full scan has cost at most $2RK$ in these units. The sparse successes therefore cost $O_\eta(m/\rho)$ inspected scale units by §4. All full scans together cost $O_\eta(K(1+\rho^{-2}(1+\log N)))=O_\eta(m(1+\log N)/\rho)$ units, including the possible last unsuccessful scan. Since a canonical recomputation costs $O(d T/h)$ arithmetic operations up to log factors, all such recomputations under these cutoffs take $O_{\eta,c}(md\,\rho^{-2}\tau^{-O(1)}(1+\log N)^{O(1)})$ bit work. This also covers building the sparse list of appended coordinates and the loads, reading only the supports of those coordinates. The dense trials obey the bound from §4, including the bit cost of their exact products.

On the reference simulation the failure bound for the spectral candidate follows by the per-step estimates in §4 and a union bound, independently of the sketch accuracy event. To bound runtime in the actual simulation, impose a global sketch-work cutoff at a sufficiently large absolute multiple of the expected-work upper bound above (with the indicated parameter constants), and the preceding sampling cutoffs. Markov's inequality on reference sketch work allows the probability of a sketch-work timeout to be made at most $1/8$ per attempt. On accurate paths within all cutoffs the actual and reference runs coincide. Therefore a single attempt aborts with probability at most $1/4$ after adjusting constants, and the probability it finishes with a false candidate is at most $N^{-c-5}$. Use $O_c(\log N)$ independent attempts, stopping at the first nonabort, and declare failure if all abort. Amplification of timeout and a union bound on false outputs give the stated error (increase $c$ internally if needed). Since $\rho^{-3}\le 8m^{3\sigma}$ this proves (2).

## 8. A centered scalar output

When (1) holds, one can produce at the same complexity, with the same high-probability convention, a centered scalar $u$ on the node with
$$
 \#\{i:u_i\ge b\},\ \#\{i:u_i\le-b\}\ge \nu m,\qquad
 E(u)\le D_0\tau d m,
 \qquad b=10^{-7},\quad\nu=10^{-18},\quad D_0=10^8 .
$$
Project $G$ onto independent uniform signs on the coordinates and subtract the mean of the resulting scalar (the centered matrix need not be written out). With $V=\sum_i u_i^2$, $U=\sum_i u_i^4$, one has $\mathbb E V\ge m/10$, $\mathbb E U\le3(4M)^2m\le55m$, $\mathbb E V^2\le55m^2$ and $\mathbb E E(u)\le110\tau d m$. Cauchy–Schwarz gives probability at least $1/22000$ for $V\ge m/20$. Markov bounds the joint failure probability of $U\le D_0m$ and the energy inequality by $165/D_0<1/22000$. On simultaneous success, interpolation gives $\sum_i|u_i|/m\ge (1/20)^{3/2}/\sqrt{D_0}>10b$. Centering gives at least $5bm$ absolute mass on each side, hence at least $4bm$ there above size $b$ in magnitude. Since $V\le\sqrt{D_0}m$, Cauchy–Schwarz gives the claimed counts. Try $O_c(\log N)$ independent projections and check the conclusions exactly. All projections use the sparse lists in (1) and a scan of the edges. The centered scalar has a common rational denominator of polynomial bit length in $\log N$ (for bounded exceptional $m$, with constants depending on $\eta$). This proves the stated replacement.
