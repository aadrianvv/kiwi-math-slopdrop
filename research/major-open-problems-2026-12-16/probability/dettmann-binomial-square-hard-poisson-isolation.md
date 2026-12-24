# Poisson isolation in Dettmann's binomial square

For fixed \(d\ge1\) and fixed \(0<p_i\le1/2\), let \(\mu\) be the product on \([0,1]^d\) of independent binary Bernoulli measures, where digit \(0\) in coordinate \(i\) has probability \(p_i\). A reflection in any coordinate allows the other convention or \(p_i>1/2\). Take a mean-\(n\) Poisson sample, or \(n\) independent points, and join distinct points independently with probability \(h(|x-y|/r_n)\), where \(r_n\downarrow0\). We assume \(h:[0,\infty)\to[0,1]\) is nonincreasing, supported in \([0,M]\) for some finite \(M\), and bounded below by \(h_0>0\) on \([0,s_0]\) for some \(s_0>0\). In particular \(h(s)={\bf1}_{\{s\le1\}}\) is included. Let \(I_n\) count the isolated vertices.

If \(\sup_n\mathbb E I_n<\infty\), then in either model
\[
 d_{\rm TV}\!\left(\mathcal L(I_n),\,\operatorname{Pois}(\mathbb E I_n)\right)\longrightarrow0.
 \tag{1}
\]
Suppose the means stay in a compact subset of \((0,\infty)\), and let \(D=\sum_{i=1}^d\log_2(1/p_i)\). The radius satisfies
\[
 n r_n^D\asymp
 \begin{cases}
  \log\log n,&p_i<1/2\text{ for every }i,\\
  \log n,&p_i=1/2\text{ for at least one }i .
 \end{cases}
 \tag{2}
\]
Such positive mean regimes are nonvacuous: for every fixed \(\lambda>0\) one may tune the radii so that \(\mathbb E I_n=\lambda\) for all large \(n\). All constants can depend on the fixed measure and connection profile.

**Historical scope.** [Dettmann (2018), Table 1 and §4.2](https://link.springer.com/content/pdf/10.1007/s10955-018-2059-0.pdf#page=11) studies the \(d=2,\ p_1=p_2\ne1/2\) binomial square. His §4.2 explicitly predicts the Poisson property for the hard graph, and describes its low-mass region count as a sketch needing careful estimates. This proves that positive prediction, distinct from the negative [non-AU fractal example](dettmann-non-au-self-similar-fractal-non-poisson-isolation.md) and [smooth \(4xy\) corner](dettmann-soft-connections-do-not-restore-poisson-isolation.md). The extension here is to finite-range profiles only, not stretched-exponential profiles with infinite support. We use a conventional dependency-neighborhood Poisson bound; the new geometric ingredient is that pairs sharing a possible neighbor still have an additional comparable-mass region, despite arbitrarily large jumps between adjacent dyadic cell weights.

## 1. The minimum cell mass in the bounded-mean regime

Write \(J_r(x)=\int h(|z-x|/r)\,\mu(dz)\). The mean isolate density relative to \(\mu\) is \(n e^{-nJ_r(x)}\) in the Poisson model, and \(n(1-J_r(x))^{n-1}\) in the fixed-count model. At depth \(k\) the dyadic product cells have side \(s=2^{-k}\) and masses
\[
 \mu(C_{\mathbf j})=\prod_{i=1}^d p_i^k b_i^{s_2(j_i)},\qquad b_i=(1-p_i)/p_i,\quad 0\le j_i<2^k,
 \tag{3}
\]
where \(s_2\) is the binary digit sum. Dyadic boundaries are null. Take depth \(k\) with \(s\) comparable to a sufficiently small fixed multiple of \(r=r_n\); the exact small constant is chosen below. Write \(\lambda_C=n\mu(C)\) and \(a_k=n\prod_i p_i^k=\min_C\lambda_C\).

The side of a fixed number of generations of ancestors is comparable to \(r\) but at least \(8Mr\). In each such parent cell \(Q\), a fixed central dyadic descendant \(Q'\) has distance at least \(Mr\) from its boundary and mass \(\mu(Q')\ge c\mu(Q)\), uniformly in \(Q,n\), by the product construction. Thus the expected number of isolates in that descendant is at least \(c\lambda_Q e^{-2\lambda_Q}\) in either model: the neighbor mass of its points is at most \(\mu(Q)\), and uniformly the parent masses tend to zero so \((1-\mu(Q))^{n-1}\ge e^{-2n\mu(Q)}\) for large \(n\). Let \(k'\) be the parent depth; \(k-k'\) is fixed. The multiset of parent intensities consists of \(a_{k'}\prod_i b_i^{\ell_i}\), for \(0\le\ell_i\le k'\), with multiplicity \(\prod_i\binom{k'}{\ell_i}\).

A bounded mean forces \(a_{k'}\to\infty\), hence \(a_k\to\infty\). To see this, on any subsequence with \(a_{k'}\) bounded above, if even the largest parent intensity is below 1 then the descendant lower bounds sum to at least \(c'n\). Otherwise increase the exponents one at a time from the all-zero vector to the all-\(k'\) vector, stopping on first reaching intensity at least 1 (or at the initial vector if already there). This gives an intensity in a fixed positive bounded interval. If every exponent lies at an endpoint, change any one of them by one toward the interior, preserving that property since all \(b_i\) are fixed positive constants. There are then at least \(k'\) parents of that intensity, and the mean diverges. Both cases contradict boundedness.

In fact the parent family with \(\ell_1=1\) and other exponents zero, of multiplicity at least \(k'\), gives \(a_{k'}\ge c\log k'\) whenever the means are bounded, by the same descendant lower bound and \(a_{k'}\to\infty\). If at least one \(b_i=1\), there are at least \(2^{k'}\) parents of the minimal intensity, improving this to \(a_{k'}\ge c k'\).

For the upper side of (2) assume the means are also bounded away from zero. The fine-cell diameter is below \(s_0r\), so \(nJ_r(x)\ge h_0\lambda_C\) for \(x\in C\). The expected isolate count in \(C\) is at most \(C_1e^{-c_1\lambda_C}\) in both models, absorbing the leading \(\lambda_C\) into the exponential. If every \(b_i>1\), put \(b_*=\min_i b_i>1\); a cell with total digit sum \(j\) has intensity at least \(a_k b_*^j\), and there are \(\binom{dk}{j}\) such cells. Since \(b_*^j\ge c_*(j+1)\), the bound
\[
 \mathbb E I_n\le C_1\sum_{j=0}^{dk}(dk)^j e^{-c_2 a_k(j+1)}
\]
tends to zero on any subsequence with \(a_k\ge C\log k\) for a sufficiently large constant \(C\). Hence \(a_k\asymp\log k\). If some \(b_i=1\), summing the cell bound over all \(2^{dk}\) cells instead gives \(a_k\le C k\), so \(a_k\asymp k\). Since \(a_k=n2^{-Dk}\) and \(s\asymp r\), these estimates imply \(k\asymp\log n\) and (2).

To obtain a prescribed fixed positive mean, for each sufficiently large \(n\) vary \(r\) from zero to a large constant. The mean is continuous, since each distance sphere has zero \(\mu\)-mass by nonatomicity in a single fiber, and a monotone \(h\) has at most countably many discontinuities. The limiting mean at zero is \(n\); for \(r\) so large that all distances divided by \(r\) are within \([0,s_0]\) it tends to zero as \(n\to\infty\). The resulting chosen radii tend to zero, since at each fixed \(r>0\) the full compact support yields a uniform positive lower bound on local neighbor mass.

## 2. A pair gains a comparable dyadic mass

For two candidate points \(x,y\), the union-neighbor mass is
\[
 J_r(x,y)=J_r(y)+\int h(|z-x|/r)(1-h(|z-y|/r))\,\mu(dz),
 \tag{4}
\]
and the reverse representation also holds. Fix any constant \(C_0<\infty\). For all pairs at separation at most \(C_0r\) that have positive probability of a mutual nonedge, at least one of the following holds, with a uniform \(c>0\):
\[
 J_r(x,y)\ge J_r(y)+c\mu(C_x),
 \qquad
 J_r(x,y)\ge J_r(x)+c\mu(C_y).
 \tag{5}
\]
Here \(C_x,C_y\) are the fine-grid cells of the two points. For a profile with no positive-length hard core (that is, \(h(t)<1\) for every \(t>0\)), take two fixed small dyadic descendants of \(C_x\) at opposite ends along coordinate 1, each having mass at least a constant times \(\mu(C_x)\). Choose the one whose entire first-coordinate interval is distance at least \(c_0s\) from \(y_1\). Every such \(z\) lies within \(s_0 r\) of \(x\) and at distance at least \(c_0s\) from \(y\). Thus the first inequality of (5) follows from (4) and \(s\asymp r\).

Otherwise put \(a=\sup\{v:h(v)=1\}>0\). A candidate pair with possible mutual nonedge must have \(|x-y|\ge ar\). Choose a coordinate \(i\) of maximal gap and order so that \(x_i\le y_i\); then \(y_i-x_i\ge ar/\sqrt d\). Choose a fixed shift \(u>0\) small compared to \(s_0\), and choose the fine side \(s\) between \(\delta r/2\) and \(\delta r\) for sufficiently small fixed \(\delta>0\) depending on \(a,u,C_0,d\). If \(x_i\ge2ur\), move the cell \(C_x\) by \(H=\lceil ur/s\rceil\) cell indices to the left in coordinate \(i\), keeping the other coordinate indices fixed. It stays in the cube. For every \(z\) in the moved cell, \(|z-x|\le s_0r\) and
\[
 (z-x)\cdot(x-y)
 \ge (u-\delta)r(y_i-x_i)-(d-1)C_0\delta r^2\ge c_1r^2.
\]
Thus \(|z-y|/r\ge\sqrt{a^2+2c_1}>a\) and the missing-neighbor factor \(1-h(|z-y|/r)\) is bounded below. The moved cell mass is at least a constant times that of \(C_x\): for its index \(j_i\ge H\),
\[
 s_2(j_i-H)\ge s_2(j_i)-s_2(H),
\]
by subadditivity of binary digit sum for addition, and \(H\) is bounded. Equation (3) then gives the mass comparison. If \(x_i<2ur\), use instead the cell \(C_y\) shifted \(H\) indices to the right in coordinate \(i\). Now \(y_i\le(2u+C_0)r\), so both old and shifted indices in this coordinate are bounded and the shift stays in the cube for all large \(n\). Their masses are again comparable, and the same dot product gives the reversed inequality of (5). This proves (5) without assuming that arbitrary adjacent dyadic cells have comparable mass.

## 3. Poisson approximation for Poisson input

Let \(I_C\) count actual isolates in cell \(C\), and \(Y_C={\bf1}_{\{I_C>0\}}\). Its expectation is at most \(\mathbb E I_C\le\lambda_C e^{-h_0\lambda_C}\). These indicators have a dependency graph of bounded degree \(B\): the state in \(C\) uses only points within \(Mr\) of that cell and edge marks among them, so nonoverlapping such windows generate independent data. In particular every possible dependent pair of cells is within a fixed \(O(r)\) distance. A fixed endpoint can have its dependent partner in only \(O(1)\) cells, since \(s\asymp r\).

By the two-point Poisson Palm formula, the ordered two-isolate intensity relative to \(\mu(dx)\mu(dy)\) is
\[
 n^2(1-h(|x-y|/r))e^{-nJ_r(x,y)}.
\]
Apply (5) to a pair in neighboring cells, or in one cell. Split orientations according to which inequality there holds. For example, using the second one yields a product of the one-point isolate intensity at \(x\) and \(n e^{-c\lambda_{C_y}}\) at \(y\), with the mutual nonedge factor bounded above by 1. On integrating over partner positions at fixed \(x\), the latter contributes at most \(C\sup_C\lambda_Ce^{-c\lambda_C}\); for the first orientation swap \(x,y\). Consequently the sum of expected ordered two-isolate counts over dependent pairs, including distinct vertices in the same cell, is bounded by
\[
 C\,\mathbb E I_n\ \sup_C\lambda_Ce^{-c\lambda_C}=o(1).
 \tag{6}
\]
This handles clumps in the soft finite-range case as well. In particular \(\mathbb E|I_n-\sum_C Y_C|=o(1)\) by the same-cell contribution. For the Bernoulli sum the two standard Chen–Stein dependency-neighborhood errors both tend to zero: the probability-product error is at most \(B(\sup_C\mathbb E Y_C)\sum_C\mathbb E Y_C=o(1)\), and the simultaneous occurrence error is at most the distinct-cell term of (6). The [Arratia–Goldstein–Gordon dependency-neighborhood bound, Theorem 1](https://dornsife.usc.edu/larry-goldstein/wp-content/uploads/sites/221/2023/06/AGG-1.pdf) therefore gives total variation to a Poisson variable of mean \(\sum_C\mathbb E Y_C\). The coupling inequality and the \(o(1)\) difference of means give (1).

## 4. Same-radius transfer to fixed count

For fixed \(n\) and its radius \(r_n\), keep the radius unchanged throughout. The Poisson-\(n\) and fixed-\(n\) means differ by \(o(1)\) as soon as either of them is bounded. Indeed on \(nJ_{r_n}(x)\le D_0\log n\) the ratio of \((1-J_{r_n}(x))^{n-1}\) to \(e^{-nJ_{r_n}(x)}\) is \(1+O((\log n)^2/n)\); the remaining contributions are negligible by either exponential bound, for a sufficiently large fixed \(D_0\). The same comparison proves boundedness of the fixed-size means for every \(m\) with \(|m-n|\le b_n=\lceil\sqrt n\log n\rceil\), using \((1-J)^{m-n}=1+o(1)\) uniformly on the same small-\(J\) region.

Now construct all fixed-size samples from the same iid sequence of points and the same independent pair marks. For \(m\le m'\) within that interval, an old isolate can only disappear, and its conditional loss chance given its position, jointly with the old isolation, is
\[
 (1-J)^{m-1}[1-(1-J)^{m'-m}]
 \le (m'-m)J(1-J)^{m-1}.
\]
Summing and splitting at \(D_0\log n/n\) shows the expected number of lost old isolates is \(O(b_n\log n/n)+o(1)\), uniformly in \(m,m'\); the large-\(J\) part is bounded by the negligible old isolate mean on that part, without multiplying by \(m'-m\). The expected new isolates is \((m'-m)/m'\) times the bounded isolate mean at \(m'\), hence \(o(1)\) by exchangeability. Poissonization takes the size \(N\) Poisson of mean \(n\), independent of the iid sequence and marks; \(\Pr(|N-n|>b_n)=o(1)\). Applying these bounds conditionally on \(N\) gives a probability \(o(1)\) that the two isolated counts differ, at the same radius. Use the already proved Poisson-input conclusion and the mean comparison to obtain (1) for exactly \(n\) points.
