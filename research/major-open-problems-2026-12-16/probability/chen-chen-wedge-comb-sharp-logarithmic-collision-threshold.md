# A collision series criterion for slowly varying line-comb profiles

**Theorem.** Let \(L:[2,\infty)\to(0,\infty)\) be measurable and slowly varying. Start with the integer line, and at each integer \(x\) attach one or two finite paths (teeth), meeting the line only at their common root \(\bar x\). Assume that the maximum of their lengths is comparable to \(|x|L(|x|)\), with fixed upper and positive lower constants for all sufficiently large \(|x|\). Let \(X,Y\) be independent ordinary discrete-time simple random walks started at the same vertex. They collide infinitely often almost surely if
\[
 \sum_{k\ge2}\frac{\log k}{kL(k)}=\infty,                              \tag{1}
\]
and finitely often almost surely if the sum converges. In particular for the symmetric profile \(f(x)=\lfloor |x|\log^\beta(|x|\vee1)\rfloor\) (with arbitrary bounded conventions at small \(|x|\)), the exact threshold is \(\beta=2\), with infinitely many collisions at the boundary. The one-sided pure-logarithmic transition is already known, as described below. An extension beyond that power-law profile is \(L(k)=(\log k)^2(\log\log k)^\delta\), where collisions are infinite exactly for \(\delta\le1\), including equality. The result is about synchronous discrete-time collisions.

**Original question and priority.** Chen–Chen (2011) left the line-base gap between logarithmic powers 1 and 2. [De Ambroggio–Ng–Nitzschner–Scali, September 2026, Theorem 3.1](https://arxiv.org/html/2609.05343v1#S3.Thmtheorem1) already closed that gap for the stated one-sided model and give the sharp pure-logarithmic threshold. We do not claim priority for that threshold. The contribution here is a uniform shunt-resolvent proof of the series criterion for arbitrary positive slowly varying profiles up to comparability, allowing one or two teeth with unequal lengths. [Barlow–Peres–Sousi (2012)](https://www.numdam.org/item/10.1214/12-AIHP481.pdf) give the power-profile transition, electrical collision estimates, and the 0–1 law used below. Their separate logarithmic question on a \(\mathbb Z^2\) base was resolved by [De Ambroggio–Nitzschner–Scali (2025)](https://arxiv.org/abs/2508.19814).

## 1. A weighted occupation and discounted base kernel

For a vertex \(v\), write \(h(v)\) for its distance from its tooth root (zero on the base), \(\mu(v)=\deg(v)\in[1,4]\), and set \(w(v)=1/(1+h(v))\). Define
\[
 W_N=\sum_{t=0}^N \mathbf1_{\{X_t=Y_t\}}w(X_t),\qquad
 q_t(u,v)=\Pr_u(X_t=v)/\mu(v).
\]
The graph is recurrent: every finite tooth excursion returns to its root, and the horizontal skeleton is the recurrent simple walk on \(\mathbb Z\). Let \(r_j=2^j\), \(T_j=\lceil r_j^3 L(r_j)\rceil\). For all sufficiently large \(j\), \(T_{j+1}/T_j\) is bounded above and bounded away from 1, \(\log T_j\asymp\log r_j\), and \(r_jL(r_j)=o(\sqrt{T_j})\). By the uniform-convergence and Potter bounds for slowly varying functions, for \(r=r_j\) the maximum tooth length is bounded above by \(C r L(r)\) when \(|y|\le4r\), and below by \(c r L(r)\) when \(|y|\ge r\). In the latter assertion use a Potter exponent less than one for \(|y|L(|y|)/(rL(r))\); finitely many small columns do not affect the former.

Fix a sufficiently large index, write \(T=T_j,r=r_j,a=e^{-1/T}\), and let
\[
 \mathcal G(u,v)=\sum_{t\ge0}a^t q_t(u,v).
\]
On a finite base interval with exterior killing (all teeth within the interval retained), the matrix of the discounted normalized kernel is \((D-aA)^{-1}=a^{-1}(\mathcal L+\lambda D)^{-1}\), where \(D\) is the original degree diagonal, \(A\) is restricted adjacency, \(\mathcal L=D-A\), and \(\lambda=a^{-1}-1\asymp T^{-1}\). Thus this is the electrical inverse with a conductance \(\lambda\mu(v)\) to ground at every vertex, multiplied by \(a^{-1}\). Eliminate the teeth by minimizing energy at a fixed base voltage; the remaining unit-conductance line has extra shunts \(v_y\) to ground. A tooth of length \(H\) contributes at least
\[
 c\lambda \min(H,\lambda^{-1/2})                         \tag{2}
\]
for large \(T\). Indeed, set its root voltage to one and inspect the first \(\ell=\min(H,\lfloor\lambda^{-1/2}\rfloor)\) edges. If a voltage falls below \(1/2\), their energy is at least \(1/(4\ell)\ge\lambda\ell/4\); otherwise those \(\ell\) ground losses together cost at least \(\lambda\ell/4\). The root shunt itself is also present. The length and time comparisons above give \(v_y\ge c/r^2\) whenever \(|y|\ge r\).

The two uniform resolvent estimates we need are
\[
 \sup_{x,y}\mathcal G(\bar x,\bar y)\le C r,
 \qquad
 \sup_x\sum_y\mathcal G(\bar x,\bar y)\le C r^2.            \tag{3}
\]
For the diagonal, send a unit flow from \(\bar x\) toward the nearer outward side, delivering current \(1/r\) to the ground shunt at each of \(r\) distinct consecutive sites outside \((-r,r)\), all within \(3r\) steps. The horizontal energy is at most \(3r\), and the shunt energy at most \(Cr\) by (2). Enlarge the finite base interval to contain these sites. The diagonal is effective resistance to ground; Cauchy–Schwarz for the positive definite inverse gives the off-diagonal bound. For the row sum, the first bound handles the fewer than \(2r+1\) sites inside \([-r,r]\). The total shunt current out of a unit source is at most one (the rest can leave at the interval boundary), hence the row sum on the outside is at most \(Cr^2\) by the shunt lower bound. Equivalently, sum the eliminated voltage equation and use positivity. Monotone convergence of the killed probabilistic kernels over expanding base intervals proves (3) on the infinite comb.

## 2. Uniform second-moment input, including a start high on a tooth

For \(T/2\le s\le C_0 T\) with any fixed \(C_0\), self-adjointness, Cauchy–Schwarz and monotonicity of \(q_{2k}(\bar x,\bar x)\) give
\[
 \sup_{x,y} q_s(\bar x,\bar y)\le Cr/T.                    \tag{4}
\]
Indeed an even diagonal term at time comparable to \(T\) is bounded by \(C/T\) times the discounted diagonal sum, by summing earlier even terms. For odd or even \(s\), split the kernel into the floor and ceiling halves, and apply Cauchy–Schwarz using the two corresponding even diagonal terms. Constants are uniform for all sufficiently large \(j\).

If \(u\) is on a tooth rooted at \(\bar y\), let \(\sigma\) be its first hit of \(\bar y\). Uniformly over lengths and starting heights, \(\Pr_u(\sigma=s)\le C/(s+1)\) for \(s\ge1\). To see this, unfold the reflected walk on \([0,H]\) to the walk in \([0,2H]\) killed on either endpoint. The mass at time \(s\) is at most the sum of the two unconstrained first-hit masses for the respective endpoints. The one-dimensional ballot bound \(\Pr(\tau_d=s)=(d/s)\Pr(S_s=d)\le C/s\) for \(d>0\) proves the assertion, including parity. Symmetry of \(q\) and first hitting give
\[
 q_t(\bar x,u)=\sum_{s=0}^t\Pr_u(\sigma=s)q_{t-s}(\bar x,\bar y).
\]
For \(T\le t\le T_{j+1}\), the portion with \(s\le t/2\) is at most \(Cr/T\) by (4). In the remainder the first-hit probability is at most \(C/T\), and the sum of the residual base kernels is at most \(C\mathcal G(\bar x,\bar y)\le Cr\). This extends (4), on that time window, to all target vertices with a base start. Summing the convolution over \(t\le T_{j+1}\) also gives
\[
 \sum_{t\le T_{j+1}}q_t(\bar x,u)\le C\mathcal G(\bar x,\bar y).
\]
From a base start there can be no positive contribution with \(h(u)>T_{j+1}\). Using one of the two heat factors in (4), bounded degrees, then summing the other in time gives
\[
\begin{aligned}
 \sup_x\mathbb E_{\bar x,\bar x}
    \sum_{t=T_j}^{T_{j+1}-1}\mathbf1_{\{X_t=Y_t\}}w(X_t)
 &\le C\frac rT\sup_x\sum_y
      (1+\log(T_{j+1}+1))\mathcal G(\bar x,\bar y)\\
 &\le C\frac{\log r}{L(r)}.                               \tag{5}
\end{aligned}
\]
There are at most two teeth per column, so the harmonic height sum in the first inequality has a uniform constant.

Here is why a nonbase common start does not add a large initial term. Write the single-walk kernel as its part killed at the root of its starting tooth, plus the first-hit convolution of the base-start kernels. The square of the sum is at most twice the sum of the two squares, and Jensen for the subprobability distribution of the first hitting time bounds the entire weighted time sum of the second square by the corresponding base bound. For the killed part let the starting height be \(h\ge1\) on a tooth of length \(H\). Its exact normalized Green kernel to height \(k\ge1\) is \(\min(h,k)\), by the unit-resistance path grounded at zero and reflected at \(H\). For \(h/2\le k\le2h\), use \(w(k)\le2/h\) and
\[
 \sum_{t,k} \Pr_h(X_t=k,\sigma>t)^2
 \le C\sum_{t}q^{\,\mathrm{killed}}_{2t}(h,h)
 \le Ch
\]
by reversibility and the Green diagonal. For the other heights use a uniform bound \(C/(1+|h-k|)\) on the maximum transition probability over time. One elementary verification is to remove killing and reflect at both ends, folding simple random walk modulo \(2H\); the binomial Gaussian upper bound summed over the images yields
\[
 C\left((t+1)^{-1/2}e^{-c|h-k|^2/(t+1)}+H^{-1}\right).
\]
Both image classes have nearest distance at least \(|h-k|\); the sum of other images uses Gaussian tails, and the same displayed bound holds for \(t\ge H^2\) by summing the full Gaussian grid. The case \(H=1\) is immediate. Taking the supremum proves the needed bound. Multiply this supremum by the ordinary Green (degree times \(\min(h,k)\)) to bound the sum of squared killed probabilities. After weighting, the low heights \(k<h/2\) cost \(O(1/h)\) each, and the high heights \(k>2h\) cost \(O(h/k^2)\); both sums are bounded absolutely.

Thus (5), together with a constant for the initial time window and the killed part, proves uniformly over all common starting points \(z\), with \(J\) large,
\[
 \mathbb E_{z,z} W_{\lfloor A T_J\rfloor}
 \le C_A\left(1+\sum_{j\le J}\frac{\log r_j}{L(r_j)}\right)
 \quad\text{for each fixed } A>0.                        \tag{6}
\]
A fixed \(A\) needs only a bounded number of extra \(T_j\)-blocks, which can be absorbed since neighboring summands are comparable. Starting indices can always be taken at one fixed sufficiently large \(j_0\).

## 3. Lower bound and classification

Take both starts at \(o=\bar0\). Kill on reaching the base sites \(\pm4r\) and retain the whole intermediate teeth in the killed domain. For \(r\le y<2r\) and any vertex \(u\) in column \(y\), the normalized killed Green \(G_D(o,u)\) equals \((4r-|y|)/2\ge r\): a unit input at the origin splits equally along the two base directions and sends no current into the pendant teeth. The exit-time mean from \(o\) is at most \(C T_j\), by summing this Green times degrees over the domain (volume \(O(r^2 L(r))\)). For a target \(u\) of height at most \(r\), \(G_D(u,u)\le Cr\) by the path from \(u\) to a grounded endpoint, and \(G_D(z,u)\le G_D(u,u)\) by first-hitting. Consequently after time \(\lfloor A T_j\rfloor\), the remaining expected normalized occupation is at most \(G_D(u,u)\Pr_o(\tau_D>\lfloor A T_j\rfloor)\le Cr/A\). Choose \(A\) a uniform sufficiently large constant. The sum of \(q_t(o,u)\) up to that time is at least \(cr\). Cauchy–Schwarz in time therefore gives at least \(cr^2/T_j\) for the sum of squared transition probabilities of each such target.

At every one of these \(r\) columns, the height interval in a longest tooth up to height \(r\) has sum of weights at least \(c\log r\), because \(r L(r)\ge r^{1/2}\) eventually. The positive-side spatial annuli \(r_j\le y<2r_j\) are disjoint. Combining their contributions at the common horizon \(\lfloor A T_J\rfloor\) gives
\[
 \mathbb E_{o,o} W_{\lfloor A T_J\rfloor}\ge
 c\sum_{j_0\le j\le J}\frac{\log r_j}{L(r_j)}.             \tag{7}
\]
Each inner time interval is allowed since \(T_j\) is eventually increasing; no independence or disjointness of time intervals is assumed.

Write \(N=\lfloor A T_J\rfloor\). For the second moment expand the square by chronological order and condition at the first collision in each ordered pair. By the product Markov property it is enough to use \(\sup_z\mathbb E_{z,z}W_N\) for the conditional future sum. Thus \(\mathbb E W_N^2\le 2\mathbb E W_N\sup_z\mathbb E_{z,z}W_N\). When the sum diverges, (6)–(7) and Paley–Zygmund give \(\Pr(W_\infty=\infty)>0\). Since the graph is recurrent, the [collision 0–1 law of Barlow–Peres–Sousi, Proposition 2.1](https://www.numdam.org/item/10.1214/12-AIHP481.pdf#page=4) gives infinitely many collisions almost surely, then transfers this to all same-vertex starts.

When the sum converges, (6) gives \(\mathbb E W_\infty<\infty\) for every common start. To conclude actual finite collision count, note that after a collision at any \(z\), the expected additional weighted mass **including that time** is uniformly at least \(c>0\). At height zero the current weight is one. At height \(h\ge1\), keep the tooth segment above \(\lfloor h/2\rfloor\) and below \(2h\), killing at the lower end and at the upper end if the tooth reaches it, otherwise naturally reflecting at the tip. Starting at \(h\), the Green diagonal is at least \(ch\) by the two parallel path resistances to these boundaries (one when no upper kill). By reversibility the two-walk expected number of collisions until either exits is at least this diagonal: the squared-kernel sum dominates the sum of even return densities, and all odd returns vanish by bipartiteness. All counted weights are at least \(1/(1+2h)\). Apply the uniform consequence at the first collision at or after time \(m\); the strong Markov property gives probability of such a collision at most \(c^{-1}\mathbb E\sum_{t\ge m}\mathbf1_{\{X_t=Y_t\}}w(X_t)\to0\). This proves the finite half without inferring an unweighted count directly from a finite weighted sum.

Finally, uniform convergence on dyadic blocks identifies convergence of \(\sum_j(\log r_j)/L(r_j)\) with (1). For \(L(r)=(\log r)^\beta\) this is the series \(\sum_j j^{1-\beta}\), proving the stated logarithmic threshold and endpoint.
