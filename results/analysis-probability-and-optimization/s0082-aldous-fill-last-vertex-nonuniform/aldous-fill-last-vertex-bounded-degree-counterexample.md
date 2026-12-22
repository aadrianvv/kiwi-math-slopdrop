# Aldous–Fill Open Problem 7.10 fails already at fixed degree

**Theorem.** There are connected simple vertex-transitive graphs of one fixed degree, with the number of vertices tending to infinity, for which the law of the last new vertex of simple random walk from a fixed vertex stays a positive total variation distance from uniform. More explicitly, take any family of simple Cayley expanders \(H_m\) with \(m\) vertices and fixed degree \(d\), and put
\[
 r=2\left\lceil\frac{m\log m}{2}\right\rceil,\qquad
 G_m=C_r\square H_m.
\]
With the walk started in cycle layer \(0\), if \(Y\) is the last new vertex and \(Y_{\rm c}\) its cycle coordinate, then
\[
 \liminf_{m\to\infty}-\mathbb E\cos(2\pi Y_{\rm c}/r)>0. \tag{1}
\]
For an explicit family \(H_m\) one can take the Cayley graphs of \(SL_3(\mathbb F_p)\) over odd primes \(p\), with the twelve generators \(I\pm E_{ij}\), \(i\ne j\): these are distinct, inverse closed and generate; the spectral gaps are uniformly positive by [Bekka–de la Harpe–Valette, Example 6.1.11 and Remark 6.1.10](https://ncatlab.org/nlab/files/BekkaHarpeValetteOnKashdanPropertyT.pdf#page=279), applying property (T) through the reduction maps. The graph degree in this example is fourteen.

The named question is [Aldous–Fill, Chapter 7 (January 1994), §7.1.5, Open Problem 7.10](https://www.stat.berkeley.edu/~aldous/RWG/book.pdf#page=246). A separate clique-cycle proof gives a weak limit but unbounded graph degree. Here only a uniform signed Fourier bias is claimed, not a limit law. [Berestycki–Hermon–Teyssier, §6, PDF p. 55](https://arxiv.org/pdf/2202.02255#page=55) already use the same cycle–transitive-expander architecture in a different size range for cover-time and uncovered-set questions; their [Theorem 4.8](https://arxiv.org/pdf/2202.02255#page=39) gives their uniform late-set law under the diameter condition and a stationary start, not this fixed-start single-last-vertex obstruction. Our aspect ratio has \(r\asymp m\log m\), outside their small-diameter positive theorem. A targeted search found no prior fixed-degree counterexample to this marginal question.

## 1. Two queries on one layer

Give every edge of \(G_m\) jump rate \(1\). The cycle process \(X\) has rate \(1\) in each direction and the \(H_m\) process \(J\) is independent of it. Ignoring holding times gives ordinary simple random walk (all graph degrees are \(d+2\)). We start the cycle in layer \(0\), and may start the vertical coordinate uniformly: by transitivity the distribution of any event expressed solely in cycle coordinates and covering full layers is the same for every initial vertical vertex. Write \(\gamma>0\) for a common lower bound on the spectral gap of the vertical continuous-time generator with edge rates \(1\).

**Long occupation.** Conditional on a cycle trajectory and a finite horizon determined by it (or by extra variables independent of \(J\)), suppose that the total time in a specified layer is \(b\). For a fixed vertical vertex \(v\), throughout an interval in that layer the event of avoiding \((\mathrm{layer},v)\) uses the vertical semigroup killed at \(v\). Its \(L^2\) norm is at most \(\exp(-\gamma t/m)\) on an interval of duration \(t\): a function vanishing at \(v\) has variance at least \(m^{-1}\) times its squared norm, by Cauchy–Schwarz, so the spectral gap bounds the first killed eigenvalue. Between these intervals use the ordinary \(L^2\) contraction. Pair the resulting product with the initial and final constant functions (both have norm \(1\) for the uniform vertical probability measure). Thus the probability that \((\mathrm{layer},v)\) is unvisited is at most
\[
                         \exp(-\gamma b/m). \tag{2}
\]
There are finitely many intervals before a finite horizon; choices of their half-open endpoints do not matter since the vertical jumps almost surely do not coincide with cycle jumps or with the independently chosen horizon.

**Few samples.** Uniformly over all deterministic distinct integer indices \(i_1<\cdots<i_N\), a stationary lazy simple random walk on \(H_m\) observed at those indices fails to have sampled every vertical vertex with probability \(1-o(1)\), provided \(N\le m\log m/4\). We prove this uniform assertion.

Fix one \(v\), let \(P=(I+P_{H_m})/2\), let \(Q\) be its killed submatrix off \(v\), and put \(f_s=\mathbb P_v(T_v^+>s)\) for \(s\ge1\). Symmetry and the column sums of \(P\) give
\[
 f_s=\mathbf1^{\mathsf T}(I-Q)Q^{s-1}\mathbf1.
\]
Since \(P\) is positive semidefinite, the eigenvalues of \(Q\) are in \([0,1)\); thus \(f_s\) is a nonnegative mixture of geometric powers and is positive and log-convex. In the two-sided stationary chain, let the age be \(0\) at \(v\) and otherwise the number \(s\) of steps since last visiting \(v\). The Markov property at that visit gives the age transition from \(s\ge1\): it goes to \(0\) with probability \(1-f_{s+1}/f_s\), otherwise to \(s+1\). This probability is nonincreasing in \(s\) by log-convexity and at most \(1/2\) by laziness. From \(0\) the age stays \(0\) with probability \(1/2\) and otherwise goes to \(1\). These transition laws are stochastically increasing in the age. Quantile simulation with independent uniforms, including one for the initial stationary age, therefore realizes each sampled avoidance indicator as a nondecreasing function of the uniforms. Harris's inequality gives
\[
 \mathbb P\{v\text{ absent from all the sampled indices}\}\ \ge\ (1-1/m)^N.
\]
Consequently the number \(U\) of missing vertices has mean at least \(m^{3/4-o(1)}\) under the stated bound on \(N\).

Its variance is \(O(N\log^2 m)\) uniformly in the index list. Indeed the common lazy spectral gap gives pairwise total variation distance at most \(1/2\) between transition rows after \(b_m=O(\log m)\) steps. This also holds across any \(b_m\) consecutive *sample steps* because their underlying time gaps total at least \(b_m\). For two possible present states with the earlier sample history fixed, maximally couple the endpoints of each successive block of \(b_m\) samples, filling each block with its conditional Markov bridges. Each unequal pair has chance at least \(1/2\) of coalescing at the next block boundary; after meeting use the same future. The expected number of discrepant future samples is at most \(2b_m\), also when the list ends partway through a block. Since \(U\) changes by at most one upon replacing one sampled coordinate, the ranges of its successive Doob martingale differences are at most \(1+2b_m\). The variance bound follows and Chebyshev gives \(\mathbb P(U=0)=o(1)\). The empty list is immediate.

To use this for a layer, realize \(J\) by an independent rate-\(2d\) Poisson clock with a step of \(P\) at every clock ring. At each entry into the layer, and at each vertical clock ring in it, record the underlying step index. Include the initial index if in the layer initially. These record exactly the vertical vertices seen by the layer. Conditional on the entire cycle trajectory, the clock, and any chosen horizon all independent of the vertical step choices, the index list is deterministic. Repeated indices can be deleted, after checking the upper bound on list size. This permits the preceding uniform lower-coverage estimate at a random horizon chosen from the cycle coupling below.

## 2. A separated forward cover event

On scale \(r^2/2\) in time and \(1/r\) in space, the cycle and its normalized occupations and visit counts converge jointly to standard Brownian motion \(B\) on \(\mathbb R/\mathbb Z\) with its continuous occupation local time \(\ell_t(x)\). In the normalization here, the occupation at \(i/r\) is
\[
 L_r(t,i/r)=\frac2r\int_0^{r^2 t/2}\mathbf1_{\{X_v=i\}}\,dv,
\]
and the count is the number of arrivals to \(i\) by that time, including the initial visit, divided by \(r\). Both converge uniformly over compact time intervals and the spatial grid under one Brownian coupling. For clarity, embed the cycle step signs in Brownian motion stopped successively on moving distance \(1/r\). The step lengths in Brownian time have mean \(1/r^2\) and variance \(O(r^{-4})\), whereas the Brownian local-time increment at the starting grid point is \(r^{-1}\operatorname{Exp}(1)\), independent of the step sign by reflection. Independent graph holding times of rate \(2\) give the same clock limit by a maximal second-moment bound. The number of visits to every residue over a fixed Brownian-time horizon is \(O_{\mathbb P}(r)\) uniformly: otherwise the sum of its independent local-time exponentials would contradict tightness of the maximum Brownian local time, except with probability bounded by the union of \(r\) exponential Chernoff errors. For counts at most \(Kr\), the partial sums of the Brownian increments and of twice the graph holding times differ from the counts by \(o_{\mathbb P}(r)\), uniformly over residues and partial counts, by the same Chernoff union bound. Maximal incomplete holds vanish after dividing by \(r\). Continuity gives the asserted three-way convergence. The exponential local-time identity follows by Tanaka's martingale \(e^{-\lambda \ell_t(0)}(1+\lambda |B_t|)\), stopped on exiting \((-1/r,1/r)\). All vertical randomness is independent of the entire Brownian–cycle coupling.

We exhibit a positive Brownian-probability event with three times \(s<t_1<t_2<T\), for deterministic finite \(T\), such that:
* From \(0\) until \(s\) the path stays in the closure of \(I=(-1/8,1/8)\) modulo \(1\);
* From \(s\) through \(t_2\) it has circular distance at least \(1/32\) from \(0\);
* \(\ell_{t_1}(1/2)<\eta/2\), while \(\min_x\ell_{t_2}(x)>2b_0\). From \(t_1\) to \(t_2\) the path stays in \(A=(3/8,5/8)\).

Here \(b_0>8/\gamma\) is fixed large and \(\eta=1/[100(d+1)]\) is fixed small. The following interval operations supply the event. Brownian motion in a proper open arc can accumulate more than any prescribed finite local time on a compact subinterval, then hit a specified interior point without exiting, with positive probability. At a chosen center, local time at first exit from a small symmetric neighborhood is a nondegenerate exponential; continuity gives a positive-probability positive uniform increment on a small interval about the center. Cover the compact set with finitely many such intervals, repeat each experiment, and travel between designated centers and endpoints inside the open arc by gambler's ruin and the strong Markov property. Brownian motion can also travel between two prescribed interior points in an arc with arbitrarily small maximal local-time increment. Divide the segment into equal steps of length \(h\). With fixed positive probability per step, the scaled walk hits the forward step before the backward one and has increment at most \(Ch\); choose finite \(C\) by continuity at the unit first exit. At most three of these spatial supports intersect any one point, giving maximal increment at most \(3Ch\).

Use these operations as follows. First pay more than \(2b_0\) on \(K=[-1/16,1/16]\) inside \(I\), then exit \(I\) on the right at \(s\). Pay more than \(2b_0\) on \([1/16,7/16]\) inside \((1/32,15/32)\), ending at \(29/64\). Cross to \(19/32\) in \((7/16,5/8)\) with maximal increment less than \(\eta/2\). Pay more than \(2b_0\) on \([9/16,15/16]\) inside \((17/32,31/32)\), ending at \(9/16\) at time \(t_1\). Finally pay more than \(2b_0\) on \([7/16,9/16]\) inside \(A\), ending at \(t_2\). These ranges cover the circle at \(t_2\); only the rapid crossing can have visited \(1/2\) by \(t_1\). The finite operations succeed with positive probability, and we can cap their durations by taking \(T\) large. The times are determined solely by the Brownian path; on failure set any unused times to zero. This is the same interval mechanism as in the clique-cycle companion; it requires no continuity of an inverse minimum-local-time clock.

Under the joint convergence, this event meets the following stronger requirements for the graph with probability bounded away from zero. The cycle path until \(s\) lies in the \(1/64\)-neighborhood of \(\overline I\); after \(s\) through \(t_2\) it never enters layer \(0\); and during \([t_1,t_2]\) it stays in the \(1/64\)-neighborhood of \(A\). At scaled \(t_1\) the layer \(r/2\) has at most \(\eta r+1\) arrivals and unscaled occupation at most \(\eta r/2\). Its vertical clock has conditional mean at most \(d\eta r\) in these times, so with probability \(1-o(1)\) the number of eligible clock rings is at most \(2d\eta r+O(1)\) by Poisson concentration. Thus the index list in that layer has length \(<m\log m/4\) for large \(m\). Section 1 shows that the graph is **not** fully covered by \(t_1\), except with probability \(o(1)\). By \(t_2\) every layer has unscaled occupation at least \(b_0 r/2\); (2) and the union bound over \(mr\) vertices ensure full cover by \(t_2\) except with probability \(o(1)\). For the long-occupation bound, condition only on the cycle–Brownian coupling, not on the vertical Poisson clock. The short-occupation estimate conditions additionally on that clock before averaging over it. Intersect the two success events by a union bound, without assuming independent visit sets.

Let \(C\) be the discrete jump index when the graph is first covered, \(Y\) the corresponding vertex, \(S\) the largest index for which the path segment \([S,C]\) still covers the graph, and \(Z\) the vertex at \(S\). On the preceding event \(Y\) belongs to the enlarged arc \(A\), and any particular vertical vertex in layer \(0\) must have been visited before time \(s\) and never later before \(C\). Hence \(S\) is no later than that last visit to the chosen vertex and \(Z\) lies in the enlarged \(I\). In particular,
\[
 \mathbb P\{ \operatorname{dist}_{\mathbb T}(Y_{\rm c}/r,Z_{\rm c}/r)>1/8\}\ge p_0>0 \tag{3}
\]
for all large \(m\), with circular distance. The event in (3) is transitive under translations of the cycle and vertical automorphisms, so the same lower bound holds when the entire starting vertex is uniform.

## 3. Suffix reversal forces a signed Fourier bias

Write \(P_G\) for the discrete graph transition, \(n=mr\), \(T_y^+\) for first positive return to \(y\) from \(y\), and \(H(z,y)=\mathbb E_z T_y\) for the ordinary discrete hitting time. For the full discrete walk \((W_j)\), let
\[
 a_{yz}=\mathbb P_y\{C<T_y^+,\ W_C=z\},
 \qquad K_y(z,x)=\mathbb E_z\sum_{j<T_y}\mathbf1_{\{W_j=x\}} \quad(z\ne y).
\]
We keep the reverse cover endpoint in the successful-excursion identity of the mixing-to-hitting companion. Put \(a_{yy}=0\). Successful core paths from \(y\) to \(z\) visit \(y\) only at the start and \(z\) only at the end. Reversing them gives successful core paths from \(z\) to \(y\) with the same probability, so \(a_{yz}=a_{zy}\). The row sum \(q=\sum_z a_{yz}\) is constant by transitivity.

For a walk started at \(x\), reversing the entire stopped cover path with endpoints \(x,Y=y\) turns it into a path from \(y\) which has covered by the end and has not yet returned to \(y\). Its first cover endpoint is \(Z\) by the maximal suffix definition. Conversely any such path ending at \(x\) reverses to a first cover ending at \(y\), because \(y\) occurs only at its last step. Reversal preserves probability, so summing over all end indices and using the strong Markov property at the successful core endpoint gives
\[
 \mathbb P_x(Y=y,Z=z)=a_{yz}K_y(z,x).
\]
For a uniformly started walk this becomes \(n^{-1}a_{yz}H(z,y)\). Thus (3), by transitivity, gives the lower bound
\[
 \sum_{z:\,\operatorname{dist}_{\mathbb T}(z_{\rm c}/r,0)>1/8}a_{oz}H(z,o)\ge p_0 \tag{4}
\]
for a root \(o\) in layer \(0\).

For \(\varphi(x)=\cos(2\pi x_{\rm c}/r)\), put \(F(x)=\mathbb E_x\varphi(Y)\). The killed Green kernel extended to zero at \(y\) satisfies \((I-P_G)K_y(z,\cdot)=\mathbf1_z-\mathbf1_y\): off \(y\) this is the usual killed inverse by reversibility, and at \(y\) it follows by summing the identity, since \(P_G\) is doubly stochastic. The reversed formula yields
\[
 (I-P_G)F(x)=\sum_y a_{xy}\varphi(y)-q\varphi(x).
\]
The first function on the right is a multiple of \(\varphi\), by cycle rotations, cycle reflection and vertical transitivity. Also \(F\) is centered because the terminal vertex from a uniform start is uniform by transitivity. As \((I-P_G)\varphi=\lambda_r\varphi\), with \(\lambda_r=2(1-\cos(2\pi/r))/(d+2)\), this proves
\[
 -F(o)=\frac{1}{\lambda_r}
                  \sum_z a_{oz}\bigl(1-\cos(2\pi z_{\rm c}/r)\bigr). \tag{5}
\]

Finally \(\max_{z,y}H(z,y)=O(r^2+mr)=O(r^2)\). To see this, in the per-edge continuous-time clock the centered Green diagonal of the product is at most
\[
 \int_0^\infty
 \left[\frac{p_t^{C_r}(0,0)-1/r}{m}
      +p_t^{C_r}(0,0)\bigl(p_t^{H_m}(v,v)-1/m\bigr)\right]dt
 =O(r/m+1).
\]
The cycle centered integral is \(O(r)\) from the Fourier eigenvalues \(2(1-\cos(2\pi k/r))\), and the second term integrates to at most \(1/\gamma\) by the vertical spectral gap. The centered Green matrix is positive semidefinite with constant diagonal by symmetry, so each off-diagonal is bounded in absolute value by that diagonal. The hitting mean in this clock is \(n\) times the diagonal minus off-diagonal Green entries at the target (solve the Poisson equation with zero target boundary); multiplication by \(d+2\) gives the discrete mean. This proves the bound. Now (4) puts mass at least \(c r^{-2}\) on the distant endpoints in the sum in (5), where the cosine defect has a fixed positive lower bound. Since \(\lambda_r\asymp r^{-2}\), (1) follows. Uniform measure gives integral zero to \(\varphi\), and \(|\varphi|\le1\), so the total variation distance is bounded below by half the bias.
