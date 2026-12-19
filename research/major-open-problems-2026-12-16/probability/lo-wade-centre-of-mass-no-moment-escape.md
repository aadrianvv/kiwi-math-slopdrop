# Lo–Wade Conjecture 1.9: diffusive lower escape for centre of mass without moments

Research proof, 19 December 2026.

Let \(X_1,X_2,\ldots\) be independent identically distributed vectors in \(\mathbb R^d\), \(S_n=\sum_{i=1}^nX_i\), and \(G_n=n^{-1}\sum_{j=1}^n S_j\). If the support of \(X_1\) is not contained in any one-dimensional linear subspace, then
\[
\boxed{\quad \liminf_{n\to\infty}\frac{\log |G_n|}{\log n}\ \ge\ \frac12\quad\text{almost surely}.\quad} \tag{1}
\]
There are no moment, symmetry, centering, or lattice assumptions.

This is precisely Conjecture 1.9 in [Chak Hei Lo and Andrew R. Wade, *On the centre of mass of a random walk*, 2017 preprint / SPA 129 (2019), 4663–4686](https://arxiv.org/pdf/1708.04470#page=4). The authors' Theorem 1.8 gives the diffusive logarithmic exponent under their mean-zero lattice and second-moment hypotheses, with Grill's simple-symmetric case credited there. Their §5 argument uses a local limit theorem and an upper bound on the oscillations of the unnormalised walk. The proof here instead isolates a random early intercept and controls the uniformly small remaining increments in an empirical metric even when arbitrarily large jumps are present. Targeted searches for the numbered conjecture and no-moment escape result did not locate an earlier resolution. No matching upper escape exponent without moments or general one-dimensional recurrence test is claimed.

If the support has affine dimension one but is not in a line through the origin, its component orthogonal to the affine direction is a fixed nonzero vector, and that component of \(G_n\) grows linearly. A singleton support is excluded. Otherwise an orthogonal projection onto a suitably chosen two-dimensional plane preserves some three affinely independent support points. Since this projection does not increase \(|G_n|\), it suffices to work in dimension two with noncollinear support.

We show that for every fixed \(0<\eta<1/8\) and dyadic \(N\) the probability of some \(k\in[N,2N]\) with \(|G_k|\le C N^{1/2-\eta}\) is summable in \(\log_2N\) (for any fixed \(C\)). All constants below may depend on the law and \(\eta\).

## 1. Uniform early scatter and trimming later increments

Put \(m=N/2\), and condition initially on the two unordered lists of increments with indices \(1,\ldots,m\) and \(m+1,\ldots,2N\), respectively. Conditional on the lists their time orders are independent uniform permutations. This follows by exchangeability on each block; repeated values can equally be distinguished with independent continuous tie labels.

Let \(\bar X\) be the early sample mean and let
\[
V=\sum_{i=1}^m(X_i-\bar X)(X_i-\bar X)^{\mathsf T}.
\]
With probability \(1-O(e^{-cN})\) the following two facts hold: \(\lambda_{\min}(V)\ge cN\), and at least \(cN\) early increments lie in a fixed bounded set. Indeed choose small disjoint balls around three noncollinear support points. One can choose their radii so that for every unit vector, at least one pair of these balls has projected separation bounded below. Each ball contains at least \(cN\) increments except with probability \(O(e^{-cN})\). The identity
\[
e^{\mathsf T}Ve=(2m)^{-1}\sum_{i,j\le m}\langle e,X_i-X_j\rangle^2
\]
then gives the first assertion. On this event put \(x_i=V^{-1/2}X_i\) and \(\bar x=V^{-1/2}\bar X\). The empirical centered squared norm sums to two. Among the \(cN\) bounded increments, each normalized norm is \(O(N^{-1/2})\); using \(|\bar x|^2\le2|x_i|^2+2|x_i-\bar x|^2\) and summing over them shows \(m|\bar x|^2=O(1)\). Hence
\[
\sum_{i\le m}|x_i|^2\le C_0. \tag{2}
\]

There is also a high-probability event on unordered lists, with failure probability \(O(N^{-10})\), on which every affine halfspace \(H\subset\mathbb R^2\) satisfies
\[
\#\{m<i\le 2N:X_i\in H\}\le C_1\#\{i\le m:X_i\in H\}+C_1\log N. \tag{3}
\]
To see this condition instead on the full pooled list of \(2N\) increments, so the early list is a uniform subset of size \(m\). The number of intersections of affine halfspaces with this numbered finite pool is \(O(N^3)\), by the VC dimension three (coincident points only decrease the number). If the full intersection has size \(j\ge A\log N\), a hypergeometric lower tail gives probability at most \(e^{-c'j}\) that the early count is below \(j/8\), half its mean. A union bound with \(A\) large gives (3); smaller intersections already fit its additive term. Thus (3) is valid also for the random halfspaces defined by rows of \(V^{-1/2}\).

Choose a constant \(K>\sqrt{C_0}\). By (2) no early point is outside \([-K,K]^2\) in normalized coordinates. Equation (3) implies that only \(O(\log N)\) later points can be outside that square. Among the later points inside it, the squared norms sum to \(O(\log N)\): for each coordinate integrate (3) for its two signed tails against \(2s\,ds\), \(0<s<K\), then use (2). For any fixed \(0<\gamma<1/8\), this proves
\[
\#\{m<i\le2N:\ |x_i|>N^{-\gamma}\}
 =O(N^{2\gamma}\log N),\qquad
\sum_{\substack{m<i\le2N\\ |x_i|\le N^{-\gamma}}}|x_i|^2=O(\log N).
\tag{4}
\]
These estimates did not truncate the sizes of the exceptional increments, only their number.

## 2. A smoothed early intercept with uniformly bounded density

For \(k\ge m\), the early positional contribution to \(N^{-1}V^{-1/2}kG_k\) has all of its early-order dependence in the same vector
\[
U=-N^{-1}\sum_{i=1}^m i\,V^{-1/2}(X_i-\bar X),
\tag{5}
\]
since \(kG_k=\sum_{i=1}^k(k+1-i)X_i\) and the early centered sum is zero. Conditional on the lists, \(U\) is independent of the entire later order. Write \(v_1,\ldots,v_m\) for the labeled normalized centered values in the early list; \(\sum_jv_j=0\) and \(\sum_jv_jv_j^{\mathsf T}=I_2\). Attach independent uniform \([0,1]\) labels \(T_j\) to them and arrange them in increasing order for the actual early permutation. This is a uniform permutation \(\pi\), independent of the ordered uniform times \(T_{(i)}\). On this coupling set
\[
U^*=-(m/N)\sum_{j=1}^m T_jv_j.
\]
Writing \(D_i=i/m-T_{(i)}\), we have \(U-U^*=-(m/N)\sum_i D_i v_{\pi(i)}\). Conditional on the ordered times, the covariance of this sum before the factor \(m/N\) is \(I_2(m-1)^{-1}\sum_i(D_i-\bar D)^2\); the diagonal and off-diagonal second moments of the permuted vectors are \(I_2/m\) and \(-I_2/(m(m-1))\), respectively. The variance and bias of uniform order statistics give \(\mathbb E\sum_iD_i^2=O(1)\). Thus, uniformly in the lists,
\[
\mathbb E(|U-U^*|^2\mid\text{lists})\le C/N,
\qquad
\mathbb P(|U-U^*|>N^{-1/4}\mid\text{lists})\le C N^{-1/2}.
\tag{6}
\]
This covers all times in the block with a single error event.

The matrix with columns \(v_j\) has orthonormal rows. Hence \(\sum_j T_jv_j\) is an isometric image of a two-dimensional orthogonal projection of independent uniforms. The projection density bound of [Rudelson–Vershynin, Theorem 1.1](https://arxiv.org/pdf/1402.4492#page=2) gives an absolute bound on the conditional density of \(U^*\), since \(m/N=1/2\). Also coordinatewise Hoeffding gives \(\mathbb P(|U^*|_\infty>R\mid\text{lists})\le C e^{-cR^2}\), using the zero mean and sums of squared coefficients. Both statements are unchanged if the complete later order is revealed.

## 3. Quadratic pieces in the normalized path

Call the later increments with normalized norm \(>N^{-\gamma}\) exceptional, and reveal their entire values and time slots. Given both lists and this information, the other later increments are still uniformly permuted in the remaining slots. Let \(b\) be their normalized mean. There are at least \(N\) remaining slots for large \(N\), by (4), and their empirical centered second moment is \(O(\log N/N)\); each centered vector has norm at most \(2N^{-\gamma}\).

Fix \(0<\theta<1/8\) and \(h=\lfloor N^{1-\theta}\rfloor\). With conditional probability \(1-O(N^{-8})\), simultaneously every contiguous sublist of length at most \(h\) of the remaining increments, in their residual time order, has normalized centered sum bounded by
\[
B_N=C\big((h/N)^{1/2}+N^{-\gamma}\big)\log N. \tag{7}
\]
Indeed each such sublist is distributed as a sample without replacement from the remaining list. For a fixed coordinate its exponential moment is bounded by the exponential moment for equal-size sampling with replacement: apply Maclaurin's inequality to the elementary symmetric mean of the positive numbers \(\exp(t(x_i-b)_j)\). The usual bounded-variable Bernstein bound, with total variance at most \(C h\log N/N\) and maximal absolute summand \(2N^{-\gamma}\), yields a tail \(O(N^{-11})\) for the threshold (7) by taking \(C\) sufficiently large. Union-bound over both signed coordinates and \(O(N^2)\) sublists. These conditional estimates concern the later order only.

Partition the integer times in \([N,2N]\) into intervals of length at most \(h\) so that \((a,k]\) contains no exceptional increment whenever \(a\) is the start of the interval containing \(k\). Do this by splitting at the deterministic mesh and immediately before every exceptional increment, starting the next interval at the exceptional increment's time. Consecutive exceptional times may yield singleton intervals, which are kept. There are \(O(N^\theta+N^{2\gamma}\log N)\) pieces. For \(k=a+u\) in a piece,
\[
N^{-1}V^{-1/2} k G_k
  = U+c_a+(u/N)V^{-1/2}S_a+\frac{u(u+1)}{2N}b+E_{a,u}.
\tag{8}
\]
Here \(c_a=N^{-1}V^{-1/2}aG_a-U\) does not depend on the early order, and neither does \(S_a\), because \(a\ge N\). All as functions of the later order and the early list, the coefficients of the polynomial in \(u\) in (8) are fixed. The residual is \(N^{-1}\sum_{j=1}^{u}\sum_{\ell=1}^{j}(x_{a+\ell}-b)\), so (7) gives \(\sup_{a,u}|E_{a,u}|\le h B_N/N\). No bound on \(S_a,c_a,b\) is required.

## 4. A planar tube bound and summation

For any planar quadratic curve on a real interval, the area of its \(\rho\)-neighborhood in \([-R,R]^2\) is at most \(C(R+1)\rho\) for \(R\ge1\) and \(0<\rho\le1\), uniformly over all coefficients. Split the interval at the at most two nonconstant coordinate-derivative zeros. On each coordinatewise monotone piece the portion inside \([-R-1,R+1]^2\) is an interval with total \(\ell^1\) curve length at most \(4(R+1)\). Its tube is covered by \(O(1+(R+1)/\rho)\) balls of radius \(2\rho\), using arc-length subdivisions. Pieces consisting of a single point obey the same bound. Only this enlarged square can contribute to the tube inside \([-R,R]^2\).

Now reveal the complete later order; on the good events above the quadratic pieces are fixed, while (6) and the density and tail bounds still apply. If \(|G_k|\le C N^{1/2-\eta}\), then \(|N^{-1}V^{-1/2}kG_k|\le C' N^{-\eta}\) by \(\lambda_{\min}(V)\ge cN\). Unless the error event (6) occurs, \(U^*\) therefore lies within radius
\[
\rho=C''\big(N^{-\eta} + N^{-1/4}
              + (N^{-3\theta/2}+N^{-\theta-\gamma})\log N\big)
\]
of one of the negatives of the quadratic pieces in (8). Take \(R=C_2\sqrt{\log N}\), \(\theta=\eta/2\), and \(\gamma=\theta/4\). By (4) the number of pieces is then \(O(N^\theta)\). The bounded-density tube union has probability at most \(C N^\theta(R+1)\rho\), a negative power of \(N\) times a fixed power of \(\log N\). The remaining errors from (2)–(7) and the tail outside \([-R,R]^2\) are summable on the dyadic sequence as well. This establishes the promised probability bound. Borel–Cantelli and a countable sequence \(\eta\downarrow0\) prove (1).
