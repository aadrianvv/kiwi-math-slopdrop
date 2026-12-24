# The exact planar impatient range law, simultaneously for all monotone schedules

Consider ordinary simple symmetric nearest-neighbor walk on \(\mathbb Z^2\), from 0. In the actual clock a crossing of an unoriented edge previously crossed \(j\) times takes \(s_j\) time, where \(1=s_0\ge s_1\ge\cdots\ge0\). Denote the number of distinct crossed edges by actual time \(t\) by \(R_t(s)\). Then there is a **single probability-one event of the ordinary walk** on which
\[
  \boxed{\quad
   \sup_s\left|\frac{R_t(s)}{t}\sum_{j\ge0}s_j
                     \exp\left(-\frac{2\pi j}{\log t}\right)-1\right|
              \ \longrightarrow\ 0 . \quad}                            \tag{1}
\]
The supremum is over all such decreasing schedules, including the infinitely impatient convention. In particular every summable schedule of total cost \(S\) has speed \(1/S\) on this recurrent graph. If \(C(h)=\sum_{0\le j<h}s_j\) is regularly varying of index \(\rho\in[0,1]\), then
\[
       R_t(s)\ \sim\ \frac{t}
                 {\Gamma(1+\rho)\, C(\lfloor \log t/(2\pi)\rfloor)}
       \qquad\text{a.s.}
\]
No regular variation is needed in (1). For example \(s_j\sim j^{-\alpha}\ell(j)\), \(0\le\alpha<1\), gives denominator \(\Gamma(1-\alpha)(\log t/(2\pi))^{1-\alpha}\ell(\log t/(2\pi))\).

This answers [Engländer–Volkov, *Impatient Random Walk*](https://link.springer.com/article/10.1007/s10959-019-00901-4), [arXiv:1709.05421](https://arxiv.org/abs/1709.05421) (2017; journal 2019), §5 Problems 1 and 3 in the planar SRW setting, not on all recurrent graphs. They explicitly count distinct unoriented edges; the constant \(2\pi\) in the renewal cutoff is not the vertex-range constant \(\pi\). The path-dependent clock is the subject of (1), not the classical bare range asymptotic. The proof uses the classical type of ordered-hit range-intersection moment bound, with new schedule-uniform error control. Targeted searches did not locate the actual-clock statement in this model. The same-paper counterexamples on general graphs and the line beta occupation law are separate scopes.

## 1. Uniform renewal input

For a fixed edge \(e_*=\{0,e_1\}\), start the walk at either endpoint, and let \(\sigma\ge1\) be the time to cross the edge next (either direction). This time has the same law at both endpoints by lattice reflection. Successive crossing gaps are consequently iid copies of \(\sigma\). Set \(a_n=\mathbb P(\sigma>n)\), and let \(J_n\) count the crossings in the first \(n\) steps from an endpoint. The renewal mass at \(k\ge1\) is
\[
 u_k=\tfrac14\,[p_{k-1}(0,0)+p_{k-1}(0,e_1)]\ \sim\ (2\pi k)^{-1}.
\]
Indeed the two rotated coordinates \(X^{(1)}+X^{(2)}, X^{(1)}-X^{(2)}\) are independent simultaneous one-dimensional fair walks; exactly one of the two indicated sites has the proper parity at time \(k-1\), and its probability is asymptotic to \(2/(\pi k)\) by the central binomial estimate. The renewal identity gives, as \(z\uparrow1\),
\[
 (1-z)\sum_{j\ge0}a_j z^j=
 \frac{1}{1+\sum_{k\ge1}u_k z^k}\sim\frac{2\pi}{\log(1/(1-z))}.
\]
For clarity, this implies \(a_n\sim2\pi/\log n\) just by monotonicity. Interpret the left side as the expectation of \(a_j\) at a geometric index of mean order \(N=(1-z)^{-1}\). Taking \(N=n^{1+\delta}\), this average is at most \(a_n+O(n^{-\delta})\), since the index is below \(n\) with at most that probability. Taking \(N=n^{1-\delta}\), it is at least \(a_n(1-o(1))\), since the index is then at most \(n\) except with vanishing probability. Let \(\delta\downarrow0\).

For every integer \(k\ge1\), \(\{J_n<k\}\) is the event that the sum of the first \(k\) iid gaps exceeds \(n\). Therefore
\[
 1-(1-a_n)^k\ \le\ \mathbb P(J_n<k)\
        \le\ 1-(1-a_{\lfloor n/k\rfloor})^k .
\]
The ratio of the middle term to the left term tends to \(1\) uniformly in \(k\): for \(k\le(\log n)^2\) the two escape tails are uniformly asymptotic, and \(1-(1-a)^k\) is concave in \(a\); above that cutoff the left term already tends uniformly to \(1\). If \(e_n(s)=\mathbb E s_{J_n}\), express \(s_j=s_\infty+\sum_{k>j}(s_{k-1}-s_k)\) to conclude
\[
 e_n(s)=(1+o(1))\,p_n\sum_{j\ge0}s_j(1-p_n)^j,\qquad
             p_n=1-\exp(-2\pi/\log n),                                 \tag{2}
\]
uniformly over schedules. Here one may replace \(a_n\) by \(p_n\) using the same concavity, since \(p_n/a_n\to1\). In particular \(e_n(s)\ge a_n\), and \(e_m(s)/e_n(s)\to1\) uniformly in \(s\) whenever \(\log m/\log n\to1\) and \(m,n\to\infty\).

## 2. Reset clocks concentrate

Let \(D_n\) be the bare edge range and \(T_n(s)=\sum_e C(N_e(n))\) the actual clock after \(n\) steps. Split the increment indices into \(b_n=2^{\lfloor 6\log_2\log n\rfloor}\) consecutive blocks with lengths differing by at most one, and let \(T'_n(s)\) be the sum of the clocks of the blocks separately, resetting all crossings at their starts. The block clock variables are independent because they use relative positions of disjoint increment lists. At the \(i\)-th step of a new block, the count of earlier crossings of the *current* edge has law \(J_{i-1}\) by time reversing the earlier increments relative to the starting endpoint of the current traversal, and conditioning on its direction. Thus, writing \(m=\lfloor n/b_n\rfloor\), their total expectation is \((1+o(1))n e_n(s)\) uniformly over schedules. In fact every \(e_{i-1}\ge e_n\), and uniformly for \(i\ge m/(\log m)^3\) the ratio tends to one by (2). The discarded \(O(n/(\log m)^3+b_n)\) early terms are bounded by one and negligible compared with \(n a_n\).

Each block clock is bounded by \(m+1\). Hoeffding shows, for every fixed \(\epsilon>0\), that the chance of a deviation at least \(\epsilon n/\log n\) is at most \(2\exp[-c\epsilon^2(\log n)^4]\), for any fixed schedule. For a common bound test the at most \(n+1\) step schedules \(s_j=\mathbf 1_{\{j<d\}}\) on \(0\le j<n\). Every other schedule restricted to those indices is their convex combination (use differences of successive costs and place the last tail mass on the all-one sequence). Both clock and mean are linear in the schedule. The union bound is summable in \(n\); therefore \(T'_n(s)/(n e_n(s))\to1\) almost surely uniformly in \(s\).

## 3. Merging costs little simultaneously

Use a binary tree of adjacent block merges, \(O(\log\log n)\) levels. At a node with two traversals of an edge counted \(u\) and \(v\), the lost cost is \(C(u)+C(v)-C(u+v)\). It is nonnegative, vanishes unless both counts are positive, and is at most \(C(\min(u,v))\). Classify edges by their total count through time \(n\), with cutoff \(K=\lceil(\log n)(\log\log n)^2\rceil\).

For the edges above the cutoff, telescope losses across nodes for each edge and use \(C(j)\le j\). The resulting bound is \(H_n=\sum_e N_e(n)\mathbf 1_{\{N_e(n)>K\}}\). At any of the \(n\) marked crossing steps, the past and future crossing counts on that edge each have a renewal law from an endpoint with a horizon at most \(n\); no independence between these counts is needed. Since \(P(J_n\ge k)\le (1-a_n)^k\) (all first \(k\) gaps must be at most \(n\)), a union bound gives
\[
                       \mathbb E H_n\le C n e^{-cK/\log n}.
\]
On every fixed geometric mesh \(n_j=\lceil(1+\delta)^j\rceil\) this implies \(H_n/(n a_n)\to0\) a.s. by Markov and Borel–Cantelli.

For the other edges the loss costs at most \(C(K)\) times the sum over merge nodes of the intersection size of the two edge ranges. Reverse the left path relative to the splitting vertex: the two relative paths are independent SRWs started at the same vertex by symmetry and disjointness of increments. Let \(I_M\) count common **vertices** of two independent paths of at most \(M\) steps; common edges are at most twice this count. Put \(h_M(x)=P_0(\tau_x\le M)\), with a hit at time zero allowed. First-hit ordering and Markov give
\[
 \mathbb E I_M^2
  \le \sum_{x,y}\bigl(h_M(x)h_M(y-x)+h_M(y)h_M(x-y)\bigr)^2
  \le 4\left(\sum_x h_M(x)^2\right)^2 .
\]
Each first hit before \(M\) permits a further \(M\)-step visit count before \(2M\), so \(h_M(x)\le G_{2M}(0,x)/G_M(0,0)\), with \(G_M=\sum_{0\le k\le M}p_k\). Convolution shows \(\sum_x G_{2M}(0,x)^2=\sum_{i,j\le2M}p_{i+j}(0,0)\lesssim M\), while \(G_M(0,0)\asymp\log M\). This proves \(\|I_M\|_2=O(M/\log^2 M)\). At each merge level the summed lengths are \(O(n)\) and all relevant lengths are at least \(m\), with \(\log m\sim\log n\). Minkowski therefore bounds the \(L^2\) norm of the sum of the range intersections over all nodes by \(O(n\log\log n/\log^2 n)\).

With \(g=\lfloor\log n/(2\pi)\rfloor\), (2) gives \(e_n(s)\ge c C(g)/g\) uniformly, and monotonic costs imply \(C(K)/C(g)\le K/g\). Thus the ratio of the low-count loss bound to \(n e_n(s)\), simultaneously all schedules, is bounded by a nonnegative schedule-free variable of \(L^2\) norm \(O((\log\log n)^3/\log n)\). Its squared norm is summable on each fixed geometric mesh. Together with the high-count estimate and concentration, this yields \(T_n(s)/(n e_n(s))\to1\) uniformly in \(s\) along the mesh, almost surely. Both clocks are nondecreasing. By (2), \(e_n(s)\) is uniformly equivalent at successive mesh points and throughout each intervening interval. Sandwich, and take a countable sequence \(\delta\downarrow0\), to conclude
\[
                       T_n(s)\sim n e_n(s)
\]
on a single event and uniformly over schedules for every integer \(n\to\infty\). For the infinitely impatient schedule this also gives \(D_n\sim n p_n\) a.s.

## 4. Invert the clock

For real \(t>1\) write \(p_t=1-\exp(-2\pi/\log t)\) and \(H_t(s)=p_t\sum_j s_j(1-p_t)^j\). It lies between \(p_t\) and \(1\). For any fixed \(0<\epsilon<1\), evaluate the clock estimates at \(n_\pm=\lfloor(1\pm\epsilon)t/H_t(s)\rfloor\). These indices tend uniformly to infinity; \(\log n_\pm/\log t\to1\) uniformly over all schedules, so (2) and concavity give \(e_{n_\pm}(s)/H_t(s)\to1\) uniformly. On the common event, the two actual clock readings bracket \(t\) eventually, simultaneously for every schedule. Their distinct-edge counts are uniformly asymptotic to \(n_\pm p_t\). In actual time no new edge can be skipped inside a flat clock interval (a new crossing takes unit time), so these counts bracket \(R_t(s)\) under the right-continuous inverse convention. Sending \(\epsilon\downarrow0\) proves (1).

Finally for \(g_0=\log t/(2\pi)\), the sum in (1) is the expected \(C(J+1)\) with \(J=\lfloor g_0 E\rfloor\), \(E\) unit exponential, by summation by parts. When \(C\) is regularly varying, divide by \(C(\lfloor g_0\rfloor)\) and use relative convergence at each \(E>0\); monotonicity of the passage costs gives a bound \(O(1+E)\). The expectation tends to \(\mathbb E E^\rho=\Gamma(1+\rho)\).
