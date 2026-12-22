# All-index deterministic LIS exponents for elliptically stable walks in every pointed cone

Let \(d\ge2\), \(0<\alpha<2\), and \(\Sigma\) be positive definite. The walk has iid increments with characteristic function
\[
           \exp\!\left[-(\xi^\top\Sigma\xi/2)^{\alpha/2}\right].
\]
This is the elliptically contoured stable law obtained by using a **common scalar stable clock** in all coordinates; independent stable coordinates are a different model. Let \(K\subset\mathbb R^d\) be a closed convex pointed cone of nonempty interior. Weak order means that each consecutive difference belongs to \(K\), strict order that it belongs to \(\operatorname{int}K\). For \(r>0\), an \(r\)-gap difference is one whose closed radius-\(r\) Euclidean ball is contained in \(K\). Let \(L_N(r)\) be the longest such subsequence of \(S_0,\dots,S_{N-1}\), \(b_N(r)=\mathbb E L_N(r)\), using \(r=0\) for ordinary weak order.

**Theorem.** There is a deterministic \(\beta=\beta_{\alpha,\Sigma,K}\in(0,1)\) such that, for weak order, strict order and every fixed \(r>0\), the logarithmic mean exponent and the almost-sure logarithmic exponent both equal \(\beta\). Moreover
\[
   b_N(r)\le C_{\alpha,\Sigma,K,r}N^\beta\quad(r>0),\qquad
   b_N(0)\le C_{\alpha,\Sigma,K}N^\beta(\log(2+N))^{\,2\alpha+1}.                     \tag{1}
\]
The almost-sure statements can be taken simultaneously for all \(r>0\). No fixed-index value of \(\beta\), no one-dimensional ordinary theorem for \(\alpha>1\), and no theorem for arbitrary stable spectral measures are claimed.

**Scope and prior.** The [fixed-covariance theorem P5d](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md) proves universal exponents and the cone formulation for finite covariance. Its [Gaussian shear lemma](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/supporting/walks/shear.md) uses orthogonal Haar coefficients at equal observation intervals; it does not apply directly to these infinite-variance increments. Here the Haar basis is changed to fit the **random clock**, with a Gaussian derivative bound uniform over every realization of that clock. The [one-dimensional stable companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/stable-walk-lis-fixed-index-exponent.md) uses endpoint bridge insertion, but can compare ordinary and fixed-gap scores there only for \(\alpha\le1\). In the present model the shear first spreads a large increase in any direction of the cone to *all* its boundary constraints; this allows transient two-dimensional occupancy to be used even at \(\alpha>1\). Targeted searches did not locate the infinite-variance cone exponent theorem.

## 1. The planar visit estimate and the margin-producing shear

For projection \(P\) onto the first two coordinates, the projected two-dimensional stable walk has density bounded by \(C_{\alpha,\Sigma}j^{-2/\alpha}\) at time \(j\), by scaling and the integrable characteristic function. Starting at any point, the expected number of visits to a square of side \(2R\), \(R\ge1\), in any finite or infinite horizon is at most \(C R^\alpha\):
\[
                    1+\sum_{j\ge1}\min\{1,C R^2 j^{-2/\alpha}\}\le C'R^\alpha .
\]
This is where \(d\ge2\) and \(\alpha<2\) enter. Markov's inequality and restarting at the first times successive batches of \(\lceil2C'R^\alpha\rceil\) visits have accumulated give a geometric tail in the number of batches, uniformly in the square and starting point. For example, restart the next batch strictly after the last visit of the previous one so the stopping visit is not counted twice. Conditional on the walk through any time \(i<N\), apply this to the square centered at \(P S_i\) and the future translated path. A union bound over \(i\) shows, with exceptional probability \(O(N^{-3})\), that every such square receives at most \(C R^\alpha\log(2+N)\) visits at or after its anchoring time \(i\).

For a maximizing weak chain keep its first position and then the first future chain position at Euclidean distance at least \(R\) from the last retained one, and continue. All discarded entries in each group project within the square of side \(2R\) centered at the group's retained position. The retained count is therefore at least \(L_N(0)/(C R^\alpha\log(2+N))\) on the visit event. Every retained consecutive difference lies in \(K\) (the cone is closed under addition) and has norm at least \(R\).

Choose a unit \(v\in\operatorname{int}K\cap\operatorname{int}K^*\). To justify such a choice, the convex hull of \(K\cap S^{d-1}\) excludes zero by pointedness; its minimum norm point \(u\) satisfies \(u\cdot x\ge\|u\|^2\) on that spherical section, so \(u\) is in the interior of the dual and in \(K\). A small perturbation towards \(\operatorname{int}K\), followed by normalization, has the required two interior properties. With \(A_s=I+s vv^\top\), there is \(c_K>0\) such that
\[
                     \overline B(A_s x,c_Ks\|x\|)\subset K
                             \quad (x\in K,\ s\ge0).                                \tag{2}
\]
Indeed \(v\cdot x\ge c\|x\|\) on \(K\), a fixed ball around \(v\) is in \(K\), and \(A_s x=x+s(v\cdot x)v\). For \(N=2^m\), take \(s=(m+1)^{-2}\) and \(R=c_K^{-1}(m+1)^2\) increased to at least one. After shear every retained difference is a 1-gap difference. Thus the mean 1-gap score of the sheared path is at least \(c\,b_N(0)/(m+1)^{2\alpha+1}\) for all large \(m\): the removed exceptional event contributes at most \(O(N^{-2})\) to \(b_N(0)\), and \(b_N(0)\ge1\).

## 2. Clock-weighted Haar, with the bound uniform in the clocks

Take iid positive \(T_i\) of Laplace transform \(\exp(-t^{\alpha/2})\), and conditionally realize \(X_i=\sqrt{T_i}\,G_i\) with independent \(G_i\sim N(0,\Sigma)\) independent of all clocks. This gives the prescribed characteristic function. Fix any clock vector \(t_i>0\), \(1\le i\le N=2^m\); the last increment may be unused. For each dyadic block \(I\) of increment indices put
\[
              w_I=(\sqrt{t_i}\mathbf1_{\{i\in I\}})_i,\qquad v_I=w_I/\|w_I\|.
\]
For its two children \(I_L,I_R\) take the wavelet
\[
              h_I=(\|w_{I_R}\|v_{I_L}-\|w_{I_L}\|v_{I_R})/\|w_I\|.
\]
This is a norm-one vector supported on \(I\), orthogonal to \(w_I\), and proportional to \(w_I\) on each child separately. Consequently nested wavelets are orthogonal; disjoint wavelets are orthogonal by their supports. With the root vector \(v_{\{1,\ldots,N\}}\), they form an orthonormal basis. In particular every \(h_I\) has **zero original-position displacement** across its entire block, since \(\sum_i\sqrt{t_i}h_I(i)=0\).

For \(0\le s\le1\) use the law of \(A_s G_i\) for normalized increments, and let \(F\) be the fixed 1-gap score of their physical positions \(\sum_{i\le j}\sqrt{t_i}(A_sG_i)\), regarded as a bounded function of the coefficient coordinates. Their orthogonal change of basis above gives \(N\) independent Gaussian vectors \(Z_\nu\) of covariance \(V_s=A_s\Sigma A_s^\top\). The log-density derivative in \(s\) of a coefficient is the centered Gaussian quadratic score
\[
           D_\nu=\tfrac12\big(Z_\nu^\top V_s^{-1}V'_s V_s^{-1}Z_\nu
                                           -\operatorname{tr}(V_s^{-1}V'_s)\big).
\]
Since \(V_s,V_s^{-1},V'_s\) are bounded uniformly on \([0,1]\), the score has a fixed exponential tail depending on \(d,\Sigma,K\) and **not** on the clocks. If \(f_t(s)\) is the conditional mean of \(F\), unconditional-in-coefficients differentiation of the product density gives \(f_t'(s)=\sum_\nu\mathbb E_s[F D_\nu]\). For each fixed finite \(N\) this differentiation uses Gaussian domination and \(1\le F\le N\).

At the wavelet \(h_I\) on increments \(l+1,\dots,r\), altering its coefficient changes physical positions only at \(l<j<r\), by support and the zero weighted sum. Let \(F_I\) be the optimum avoiding those interior indices. It is independent of \(D_\nu\) under this **fixed-clock** product Gaussian law. Thus the score term uses \(F-F_I\) instead. For one common optimizing chain this loss is at most the number of its deleted indices, since deleting entries preserves a gap: sums of \(r\)-gap differences have margin at least the sum of their margins. At each wavelet level those index sets are disjoint, so the sum of losses is at most \(F\). The root coefficient costs one additional \(F\). As in the equal-clock argument,
\[
              |f_t'(s)|\le(m+1)\mathbb E_s[F\max_\nu |D_\nu|]
                            \le C(m+1)^2 f_t(s).
\]
For the last inequality split the maximum at \(C_1(m+1)\) with \(C_1\) large: its tail is at most \(C N e^{-c u}\); multiplication by \(F\le N\) still gives a bounded tail contribution, absorbed since \(f_t\ge1\). The estimate is uniform over all strictly positive clock vectors. Integrate to \(s=(m+1)^{-2}\) and average over the clocks. Combining with §1 gives
\[
                  b_{2^m}(1)\ge c\,b_{2^m}(0)/(m+1)^{2\alpha+1}.                   \tag{3}
\]
The shear comparison is solely a one-scale comparison of means. No fine bridge has been conditioned on its selected rich chain, and no moments of the random clock were needed.

## 3. Stable bridge insertion and the exponents

For either kind of score on \(n\) positions, stopping when the first prefix reaches \(\lceil2b_n(r)\rceil\) and using the independent suffix gives the geometric tail \(2^{-k}\) at levels \(k\lceil2b_n(r)\rceil\), as in [Angel–Balka–Peres, (2.4)](https://arxiv.org/pdf/1407.2860#page=11). Indeed the prefix score reaches that level exactly, full score is at most prefix plus suffix scores, and the fresh suffix is dominated by a full \(n\)-position score. Hence the second moment is at most a constant times \(b_n(r)^2\) and the chance of half that mean is bounded below, uniformly in \(n\).

The usual isotropic stable density estimate ([Bogdan–Grzywny–Ryznar, Corollary 23 and Eq. (2)](https://arxiv.org/pdf/1305.0976#page=17)), transported by an invertible linear map for \(\Sigma\), is
\[
                    p_t(x)\asymp_{\alpha,\Sigma,d}
                          \frac{t}{(t^{1/\alpha}+\|x\|)^{d+\alpha}} .
\]
For a block of \(m_1\ge2\) steps inspect its first \(\ell=\lfloor m_1/2\rfloor\) positions, including its start. The mean score there is at least \(b_{m_1}(r)/3\) by subadditivity. With fixed positive probability they provide a chain of score at least \(b_{m_1}(r)/6\), and also the path through step \(\ell\) stays within \(H m_1^{1/\alpha}\) of the start, by the second-moment bound and Lévy's maximal inequality, with large fixed \(H\). That inequality works for the Euclidean norm: after the first passage, symmetry of the future displacement and the triangle inequality give conditional probability at least \(1/2\) of exceeding the same norm threshold at the end. Given total block displacement \(x\), on this confined prefix event the likelihood ratio is \(p_{m_1-\ell}(x-S_\ell)/p_{m_1}(x)\), uniformly bounded below by the displayed stable density bounds. This gives the same positive lower success probability **conditional on any endpoint increment**.

Tile \(nm_1\) observations by \(n\) half-open blocks of length \(m_1\), using the next step for the final endpoint if needed. Normalized block starts are exactly an original stable walk by stability. Take an optimal \(r\)-gap chain of those starts for \(r>0\) using only the coarse endpoints and a deterministic tie rule. Retaining every \(J\)-th term gives margin at least \(Jr\) for each consecutive coarse difference. Take \(Jr>2H+r\). Conditional on the endpoints, harvest the confined prefix chains on the selected blocks that succeed. Their ordering across blocks still has physical margin at least \(r\), since their two harvesting displacements cost at most \(2H m_1^{1/\alpha}\). Take conditional expectations, then average:
\[
                       b_{nm_1}(r)\ge c_{\alpha,\Sigma,K,r}\,b_n(r)b_{m_1}(r).
                                                                                    \tag{4}
\]
For \(m_1=1\) reduce the constant if necessary. Only selection from the coarse path is used; conditioning on the total displacement of each block gives ordinary independent bridges, and even their independence is not needed once the individual success bounds hold.

For \(a_n=b_n(r)\), iterating (4) at a fixed \(n\) and using monotonicity between powers gives \(\liminf_{N\to\infty}\log a_N/\log N\ge\log(c a_n)/\log n\). Let \(n\) tend to infinity along the limsup. The common limit \(\beta\) follows, and the same inequality at any fixed \(n\) gives \(a_n\le n^\beta/c\). Fixed gap sizes have the same exponent by retaining every constant number of points when the required margin is increased. Then (3), monotonicity between dyadic sizes, and the fixed-gap upper estimate give the weak upper bound (1) and the same weak mean exponent. Strict scores are sandwiched.

For the almost-sure upper exponent use Markov on dyadic sizes and summability for each fixed positive power slack. For the lower, partition \(2^j\) observations into \(2^{\lfloor\sqrt j\rfloor}\) consecutive blocks of equal size. Their scores depend only on disjoint internal increments, regardless of starting values. Each block reaches half its mean with fixed positive probability, so failure for all blocks is summable in \(j\). Their lengths have logarithm \((1-o(1))j\log2\), proving the lower exponent on dyadic sizes. Monotonicity and a countable collection of integer gap sizes give the stated simultaneous lower bounds.

Finally \(\beta>0\) since \(b_n(r)\to\infty\): for any fixed \(k\), many disjoint trials of \(k\) consecutive increments in the \(r\)-interior of \(K\) eventually furnish a \((k+1)\)-term gap chain, as each has fixed positive probability. Choose some \(n\) with \(c b_n(r)>1\) in (4). For \(\beta<1\), split \(3m_1\) positions into three equal blocks. With fixed positive probability each outer block has a confined high score at least \(b_{m_1}(r)/2\) (use the same maximal and moment estimates). The connecting increments from the last position of the first block up to the third block's start are disjoint from both internal paths. With fixed positive probability their net displacement in the direction \(v\) is below \(-4H m_1^{1/\alpha}\), by the nondegenerate stable marginal. On that joint event every third-block value has \(v\)-projection below every first-block value, so a chain uses at most one outer block, losing at least \(b_{m_1}(r)/2\) from the sum of individual scores. This yields \(b_{3m_1}(r)\le(3-\eta)b_{m_1}(r)\) with \(\eta>0\) fixed, hence \(\beta<1\).
