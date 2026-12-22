# Soft edges do not restore Poisson isolation in Dettmann's corner model

[Carl Dettmann (2018), §§4.1–4.2](https://link.springer.com/article/10.1007/s10955-018-2059-0) predicts non-Poisson isolation for the hard random geometric graph with density \(4xy\) on the unit square and explicitly asks whether replacing deterministic edges by soft connections can restore Poissonness. His principal soft family uses \(h(s)=e^{-s^\eta}\) and his §4.3 gives finite-size numerical evidence. For this \(4xy\) model the answer is no for **every** finite \(\eta>0\), indeed for the broader class below, throughout the whole scaling window with bounded positive mean. We also obtain the exact limiting spatial process and distinguish quantitatively the hard and soft count tails. This does not address the separate binomial-square fractal question in that same §4.2, or arbitrary connections with no short-range lower bound.

## 1. Statement

Place a Poisson sample of mean \(n\), or exactly \(n\) independent points, with density \(4xy\) on \([0,1]^2\). Conditional on all positions, join pairs independently with probability \(h(|x-y|/r_n)\), with \(r_n\downarrow0\), \(n\to\infty\). The radial measurable connection function \(0\le h\le1\) is bounded below by a positive constant on a neighborhood of zero, and
\[
                        \int_{\mathbb R^2}(1+|z|)^2 h(|z|)\,dz<\infty .
\tag{1}
\]
Write \(c_n=nr_n^4\). Let \(I_{c,h}\) denote the number of isolated vertices in the graph on the Poisson process on \(\mathbb R_+^2\) of intensity \(4cxy\), with connection probability \(h(|x-y|)\). It has a finite positive mean for every \(c>0\). If \(c_n\to c\in(0,\infty)\), the finite point measure of isolated locations divided by \(r_n\) converges in **total variation** to the isolated-point measure of this quadrant graph, with convergence of all count moments. In every sequence for which the finite-sample isolated count has mean bounded away from zero and infinity, \(c_n\) stays in a compact subset of \((0,\infty)\). None of the subsequential count laws in this window is Poisson.

For each fixed \(c>0\) and every \(h\) as in (1),
\[
 -\log\mathbb P(I_{c,h}\ge k)\ \ge\ C_{c,h}\,k^{4/3}(\log k)^{-1/3}\quad (k\ \text{large}).
 \tag{2}
\]
The bound is sharp in order for **every** \(h(s)=e^{-s^\eta}\), \(0<\eta<\infty\). In contrast,
\[
 -\log\mathbb P(I_{c,h}\ge k)\asymp_c k^2/\log k
 \quad\text{for }h(s)={\bf1}_{\{s\le1\}} .
 \tag{3}
\]
Finally, for each fixed factorial order \(k\) and \(h(s)=e^{-s^\eta}\) the high-\(c\) asymptotic is
\[
 \mathbb E[(I_{c,h})_k]\sim D_{\eta,k}\,
       c^{-3k-\eta\binom{k}{2}} e^{-c M_{\eta,k}},\qquad
 M_{\eta,k}=\frac{2\Gamma(4/\eta)}{\eta}
         \sum_{j=1}^k(-1)^{j+1}\binom kj j^{-4/\eta},
 \tag{4}
\]
with explicit \(D_{\eta,k}>0\) below; \((i)_k=i(i-1)\cdots(i-k+1)\). Here the \(c\to\infty\) asymptotic in (4) is for the limiting quadrant model, distinct from the fixed-\(c\), \(k\to\infty\) statements (2)–(3).

## 2. Limit and identification of the window

Rescale by \(r_n^{-1}\). The domain is \(Q_L=[0,L]^2\), \(L=1/r_n\), and the intensity in Poisson sampling, or \(n\) times the one-point density in fixed-count sampling, is exactly \(c_nF(z)\), \(F(z)=4z_1z_2\). Let
\[
                      J_L(x)=\int_{Q_L}F(y) h(|y-x|)\,dy .
\]
Uniformly for \(L\ge2,\ x\in Q_L\), we have
\[
             a(1+x_1)(1+x_2)\le J_L(x)\le A(1+x_1)(1+x_2).
 \tag{5}
\]
The upper bound follows from (1) and \(y_i\le(1+x_i)(1+|y-x|)\). For the lower bound choose a small interval in each coordinate of fixed positive length within the short-range neighborhood of \(x_i\), displaced forward if \(x_i\le1\) and backward if \(x_i>1\). This product stays inside \(Q_L\), has all its \(y_i\ge a'(1+x_i)\), and lies in the lower-bound range of \(h\). The identical bounds hold in the quadrant (with \(L=\infty\)).

For Poisson sampling the expected isolated density is \(c_nF(x)e^{-c_nJ_L(x)}\), by independent thinning of neighbors under the Palm law. In fixed-count sampling it is \(c_nF(x)(1-c_nJ_L(x)/n)^{n-1}\), bounded above by \(c_nF(x)e^{-c_nJ_L(x)/2}\) for \(n\ge2\). If \(c_n\) stays in a positive compact interval, the expected number of isolated points outside \([0,R]^2\) tends to zero as \(R\to\infty\), uniformly, by (5) and integrability of \(x_1x_2 e^{-a'(1+x_1)(1+x_2)}\). The same holds for the quadrant. Points in \([0,R]^2\) have vanishing probability to have any edge to a point outside \([0,S]^2\) as \(S\to\infty\) at fixed \(R\): the expected number of such edges is bounded by the intensity product integral with \(h\), since the Poisson pair intensity is the product and the binomial pair intensity is no larger. The integral tends to zero by (1).

In a fixed window \([0,S]^2\), Poisson samples with \(c_n\to c\) admit an exact configuration coupling except with probability at most the \(L^1\) difference of their intensities. Fixed-count samples have probability \(O(1/n)\) per point to enter this window. First couple the binomial window total with the Poisson total by the Bernoulli–Poisson bound, then use their identical conditional iid locations given the total. Couple all internal edge coins identically when configurations agree. On the good event there are no isolated points beyond \(R\) and no edges from the \(R\) window past \(S\), so the isolated point measures match exactly. Taking \(n\to\infty\), then \(S,R\) large in this order of dependency, proves the claimed total variation. All fixed factorial moments also converge: the integrals in §3 below have integrable domination uniformly for \(c_n\) in a compact interval, since the intensity mass for the union of \(k\) neighbor functions is at least their average and (5) applies termwise. In the fixed-count formula replace the final exponential by \((1-c_n J/n)^{n-k}\), where \(J\) is the union mass in \(Q_L\); it is bounded by \(e^{-c_n J/2}\) for \(n\ge 2k\) and has the same pointwise limit. The factor \((n)_k/n^k\) tends to one.

If \(c_n\to\infty\), the same expected density bound in (5) gives mean tending to zero. If \(c_n\to0\), let \(t=\min(c_n^{-1/2},L/4)\). Then \(t\to\infty\) and \(c_nJ_L(x)=O(1)\) on \([t,2t]^2\). The isolation probability there is bounded below by a constant in either model (in the fixed-count case use \((1-O(1/n))^{n-1}\)). The expected number there is at least a constant times \(c_nt^4=\min(c_n^{-1},n/256)\to\infty\). This proves the claimed necessity for the mean window, including oscillating sequences by taking subsequences. For fixed \(c>0\) the mean in the quadrant is finite by (5) and strictly positive by the exact positive one-point integrand on the interior.

## 3. Large isolation counts at fixed \(c\)

For \(k\) distinguished points \(\mathbf x=(x_1,\ldots,x_k)\) in the quadrant put
\[
 J(\mathbf x)=\int_{\mathbb R_+^2}F(y)
     \left[1-\prod_{i=1}^k(1-h(|y-x_i|))\right]dy .
\]
Their required mutual nonedges contribute \(\prod_{i<j}(1-h(|x_i-x_j|))\). Each remaining Poisson point must miss all \(k\) independently, so the probability of no neighbors among them is \(e^{-cJ(\mathbf x)}\) by thinning. Thus the factorial formula is
\[
 \mathbb E[(I_{c,h})_k]= c^k\int \prod_i F(x_i)\,
        \prod_{i<j}(1-h(|x_i-x_j|))\, e^{-cJ(\mathbf x)}\,d\mathbf x .
 \tag{6}
\]

**Upper bound.** Tile the quadrant into small half-open square cells indexed by \(v=(i,j)\in\mathbb Z_{\ge0}^2\), with diameter in the range where \(h\ge h_0>0\), taking \(h_0<1\). Their \(F\)-masses are comparable to \(q_v=(1+i)(1+j)\), even at the axes. Let \(m_v\) be the number of distinguished points in cell \(v\), and \(J_0\) the number of occupied cells. Neighbor-union mass on every occupied cell is at least \(h_0\) times that cell mass, by any one of its distinguished points. These cells are disjoint, so \(cJ(\mathbf x)\ge a c\sum_{m_v>0}q_v\). Within each cell the mutual nonedges contribute at most \(e^{-b\binom{m_v}2}\), \(b=-\log(1-h_0)>0\). Therefore the integral in (6) divided by \(k!\) is bounded by
\[
 \sum_{\sum m_v=k}\ \prod_{v:\,m_v>0}
     e^{-a c q_v}\,e^{-b\binom{m_v}2}\frac{(A c q_v)^{m_v}}{m_v!}.
 \tag{7}
\]
This covers all labeled assignments, with the displayed factorials exactly removing their multiplicities. Use the exponential series to absorb each factor \((A c q_v)^{m_v}/m_v!\) into \(e^{a c q_v/2}\) times a fixed constant to power \(m_v\). After also absorbing the linear term in \(\binom{m_v}2\), the bound in (7) is \(C^k\) times the sum of \(\exp[-a'\sum_{\rm occ}q_v-b'\sum m_v^2]\) for some \(a',b'>0\).

There are at most \(O(Q\log(2Q))\) cells with \(q_v\le Q\), by summing \(\lfloor Q/i\rfloor\) for \(1\le i\le Q\). Hence for \(J_0\) occupied cells their \(\sum q_v\ge C J_0^2/\log(2J_0)\), by discarding at most half the cells below a suitable constant times \(J_0/\log(2J_0)\). Also \(\sum m_v^2\ge k^2/J_0\). By splitting at \(J_0=k^{2/3}(\log(2k))^{1/3}\), the two terms together are at least \(C k^{4/3}(\log(2k))^{-1/3}\). Use half of each exponent for this estimate; the sum of all occupancies with the other half of the exponents is bounded by the convergent product \(\prod_v(1+e^{-a' q_v/2}\sum_{m\ge1}e^{-b'm^2/2})\). Since \(\mathbb P(I_{c,h}\ge k)\le\mathbb E[(I_{c,h})_k]/k!\), this proves (2). For hard edges no two isolates can occupy a cell of diameter \(<1\), so \(J_0=k\) in (7). Keep only the mass term to obtain the stronger upper bound in (3). These decay rates are both faster than that of any Poisson law with positive mean, whose single mass at \(k\) is \(\exp[-k\log k+O(k)]\) by Stirling. Thus no positive-mean scaling limit is Poisson, for any of the connection functions in the statement.

**Matching lower bounds.** For the soft family put \(Q=k^{2/3}(\log k)^{-2/3}\), \(R=(B\log k)^{1/\eta}\) with a large fixed \(B\). There are \(\asymp Q\log Q\) integer lattice points \((i,j)\) with \(i,j\ge 2R+2\) and \(Q/2\le ij\le Q\): for the lower bound sum the allowed \(j\)'s over \(\lceil 2R+2\rceil\le i\le Q/(4\lceil2R+2\rceil)\), giving order \(Q\log(Q/(2R+2)^2)\). Place a small box of side \(1/4\) at each such point, with distinct boxes separated by a fixed positive distance. Select \(J_0\asymp Q\log Q\) boxes and require exactly \(m_v=\lfloor k/J_0\rfloor\) or \(\lceil k/J_0\rceil\) points in them with total \(k\). Each Poisson mean \(\lambda_v\asymp_c Q\) exceeds \(m_v\) for all large \(k\), so the occupancy probability is at least \(\prod_v e^{-\lambda_v}\ge e^{-C QJ_0}\). Given the counts, the point densities within each selected box have bounded ratio to uniform and locations are independent.

Let \(S\) be the sum of \(-\log(1-h(|x_i-x_j|))\) over all pairs of those \(k\) points. Inside a box its expected pair cost is finite uniformly, since near a collision it is \(O(1+|\log|x_i-x_j||)\). Between boxes at lattice separation \(z\ne0\) it is bounded by a summable function of \(z\), since the boxes are separated and \(h(s)=e^{-s^\eta}\). The inequality \(m_vm_w\le(m_v^2+m_w^2)/2\) then gives \(\mathbb E S\le C\sum_v m_v^2=O(k^2/J_0)\); Jensen gives probability of all mutual nonedges at least \(\exp(-C k^2/J_0)\).

The external Poisson points (outside selected boxes) are still independent of the occupancy and local points. Uniformly in the latter points, their total potential neighbor-union mass is \(O(Q^2\log Q)\): the union of the \(R\)-balls around selected points lies inside \((1+y_1)(1+y_2)\le C Q\), by the lower cutoff on both coordinates. Integrating \(F\le4(1+y_1)(1+y_2)\) over this last region gives \(O(Q^2\log Q)\). Outside the union of \(R\)-balls, bound the union function by the sum of the \(h\)'s. Each term has mass \(O_\eta(Q e^{-R^\eta/2})\) by the polynomial weight bound used in (5), so their sum is \(o(1)\) for sufficiently large \(B\). Thus the probability of no external neighbors is at least \(\exp(-C Q^2\log Q)\) regardless of local point positions. Multiply all three lower probabilities. With this choice of \(Q\) their negative logs are \(O(k^{4/3}(\log k)^{-1/3})\). For hard edges, choose \(k\) boxes in the same hyperbolic strip with \(Q=C k/\log k\) and centers on a spacing-three lattice, which still gives at least \(k\) boxes for large enough fixed \(C\). Require one point in each, so all mutual edges are absent automatically. Their unit neighborhoods have total mass at most \(C kQ\) even if they overlap, by summing individual masses from (5). The exact occupancy cost and probability of no external neighbors are both at least \(\exp(-C kQ)\). This proves the remaining direction of (3).

## 4. Explicit high-density factorial asymptotics for soft connections

Fix \(\eta>0\) and \(k\). Write \(h(s)=e^{-s^\eta}\), \(g_k(s)=1-(1-h(s))^k\). Pointwise AM–GM gives
\[
 1-\prod_i(1-h(|y-x_i|))\ \ge\ \frac1k\sum_i g_k(|y-x_i|).
\]
For \(A_k(x)=\int_{\mathbb R_+^2}F(y)g_k(|y-x|)\,dy\), change variables to \(z=y-x\) and keep the original quadrant of \(z\). The weight there is \(4(z_1+x_1)(z_2+x_2)\). Hence
\[
 A_k(x)\ge M_{\eta,k}+k d_{\eta,k}(x_1+x_2),\quad
 M_{\eta,k}=A_k(0)=2\int_0^\infty s^3g_k(s)\,ds,\quad
 d_{\eta,k}=\frac4k\int_0^\infty s^2g_k(s)\,ds>0 .
\tag{8}
\]
The minimum mass \(J(\mathbf x)=M_{\eta,k}\) occurs only at all \(x_i=0\) on the closed parameter space, where the AM–GM is equality. This boundary point is only a variational minimizer, not a way to place coincident sample points. Equation (8) gives the global linear lower bound \(J(\mathbf x)\ge M_{\eta,k}+d_{\eta,k}\sum_i(x_{i1}+x_{i2})\).

To compute the first variation there, translations of \(h(|y|)\) are differentiable at zero in \(L^1((1+|y|)^2dy)\): its weak gradient is locally integrable (\(O(s^{\eta-1})\) near zero) and exponentially decaying at infinity, so this follows by integrating the translated gradient and its translation continuity. In the finite product defining \(J\), the joint quadratic remainder is \(o(\sum_i|x_i|)\), since each translation increment has weighted \(L^1\) norm \(O(|x_i|)\) and supremum norm \(o(1)\) by uniform continuity. Therefore \(J\) has a first variation, with the same coordinate coefficients for each distinguished point by symmetry in their labels. Along a common displacement \(x_i=x\) it equals \(A_k(x)\). The strips \(z_i\in[-x_i,0]\) omitted in (8) contribute \(O(|x|^2)\) near zero: one weight factor is at most \(x_i\), the strip width is \(x_i\), and the remaining radial integrals are finite uniformly. Thus the common-displacement derivative is exactly \(k d_{\eta,k}\) per coordinate, and the linear coefficient in \(J\) is \(d_{\eta,k}\) per distinguished coordinate.

Substitute \(x_i=u_i/c\) in (6). Each intensity element contributes \(4c^{-3}u_{i1}u_{i2}\,du_i\), and each mutual nonedge contributes \(c^{-\eta}|u_i-u_j|^\eta(1+o(1))\) at distinct fixed \(u_i,u_j\). The linear bound in (8) and \(1-e^{-w}\le w\) dominate the normalized integral by an integrable exponential times a polynomial. Dominated convergence gives (4), with
\[
 D_{\eta,k}=4^k\!\int_{(\mathbb R_+^2)^k}
          \prod_i u_{i1}u_{i2}\,
          \prod_{i<j}|u_i-u_j|^\eta\,
          e^{-d_{\eta,k}\sum_i(u_{i1}+u_{i2})}\,d\mathbf u .
\]
Expanding \(g_k\) and integrating \(s^3e^{-j s^\eta}\) gives the stated \(M_{\eta,k}\). In particular \(M_{\eta,2}=(2-2^{-4/\eta})M_{\eta,1}<2M_{\eta,1}\), so the second factorial moment divided by the squared mean grows exponentially with \(c\). This additional high-density behavior is independent of the all-\(c\) non-Poisson proof in §3.