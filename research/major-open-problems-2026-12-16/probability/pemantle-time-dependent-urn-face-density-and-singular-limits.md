# Density on every face, and a full-support dimension-zero limit, for Pemantle's urn

**Question and scope.** [Pemantle (1990), final printed p. 637](https://www2.math.upenn.edu/~pemantle/papers/timedependenturn.pdf#page=11) asks when the limit law of the time-dependent Pólya urn is absolutely continuous, after proving it is nonatomic off the endpoints. His paper describes the constant-increment beta law and a fast-decaying, finite-total Cantor regime. [Chen (online 2019), *A time-dependent Pólya urn with multiple drawings*](https://doi.org/10.1017/S0269964819000093) gives an absolute-continuity result for bounded reinforcements, and [Chen, Su and Zhang, *Multiple-drawing dynamic Friedman urns with opposite-reinforcement*, concluding discussion](https://doi.org/10.1017/S0269964822000535) explicitly notes the remaining intermediate regime. We settle the interior regularity in the entire integer-increment single-draw model and more widely for real increments with a square-summable inverse total. We also construct a genuinely infinite-total, nonincreasing real schedule whose limit is nonatomic and supported on a dimension-zero set despite having full topological support. No characterization for arbitrary real schedules is claimed. This concerns the interior/face law, distinct from the separate Sidorova domination/monopoly criteria.

For \(d\ge2\) take initial masses \(w_i>0\), total \(T_0\), and deterministic increments \(\sigma_n>0\). At each step draw color \(i\) with probability equal to its current mass fraction and add \(\sigma_n\) to that color. Write \(T_n=T_0+\sum_{j=1}^n\sigma_j\), \(r_n=\sigma_n/T_n\), \(W_n\) for the mass vector, and \(X_n=W_n/T_n\). The coordinates are bounded martingales and \(X_n\to X_\infty\).

**Theorem A.** Suppose
\[
                        \sum_{n\ge0}T_n^{-2}<\infty.                  \tag{1}
\]
On each relative interior of a positive-dimensional face of the share simplex, the restriction of the law of \(X_\infty\) is either zero or *equivalent* to Lebesgue measure on that face. On the full interior it is nonzero exactly when \(\sum_n r_n^2<\infty\). In particular all positive integer schedules and all schedules in a fixed positive mass lattice satisfy (1). For two colors the result allows atoms at 0 and 1, but there is no other singular part.

**Theorem B.** For every finite \(d\ge2\) with initial masses all 1, there is a nonincreasing positive dyadic schedule \(\sigma_n\downarrow0\) with \(T_n\to\infty\) for which \(X_\infty\) is nonatomic, has full support in the simplex and is carried by a Borel set of Hausdorff dimension zero. It has no mass on the boundary.

## 1. The forward mass-density maximum principle

Let \(H_T=\{w\in\mathbb R^d:\sum_i w_i=T\}\), using Euclidean \((d-1)\)-dimensional measure and restricting to its nonnegative simplex. If a mass law has density \(f_{n-1}\) on \(H_{T_{n-1}}\), extend it by zero to the rest of that hyperplane. Its next mass density, for \(w\) in the new simplex, is
\[
  f_n(w)=\sum_{j:w_j\ge\sigma_n}
                 \frac{w_j-\sigma_n}{T_{n-1}}\,
                       f_{n-1}(w-\sigma_n e_j).                      \tag{2}
\]
The transport is a translation between parallel hyperplanes, so there is no Jacobian here. A killed law obeys the same recursion at permitted points, with zero elsewhere. Finite iterations of (2) preserve boundedness (for instance the upper constant can grow by at most \(d\) at each step).

Fix an interior coordinate cutoff \(\varepsilon>0\). After a deterministic time \(N\) with \(r_n<\varepsilon\) for all \(n>N\), kill on the first failure of \(\min_j X_{n,j}\ge\varepsilon\) at or after \(N\). At an allowed point for step \(n\), \(w_j\ge\varepsilon T_n>\sigma_n\) for all \(j\). The coefficients in (2) sum to \(1-(d-1)s_n\), where \(s_n=\sigma_n/T_{n-1}\). Since \(1-(d-1)s\le (1+s)^{-(d-1)}\) for \(s\ge0\), the killed supremum of the mass density is at most \((T_N/T_n)^{d-1}\|f_N\|_\infty\). On normalized shares the density supremum is bounded uniformly in \(n\), because rescaling the hyperplane multiplies the density by \(T_n^{d-1}\). The finite-time killed measures converge weakly to the law of \(X_\infty\) restricted to paths never killed: for any continuous test the indicators of survival decrease to the indicator of infinite survival and the share converges almost surely. The same density bound passes to the limit by testing against nonnegative continuous functions. Exhausting eventual-interior paths by the countably many cutoffs \(N,\varepsilon\) shows absolute continuity there for any bounded-density initial mass law, whenever \(r_n\to0\).

For a lower bound, assume \(\sum_n r_n^2<\infty\). Start from the uniform mass density at a late time \(N_*\) with \(s_n\le 1/[2(d-1)]\) for \(n>N_*\). In the unkilled forward recursion the coefficients sum to \(\sum_j(w_j-\sigma_n)_+/T_{n-1}\), which is at least \(1-(d-1)s_n\) on the entire new simplex. Every retained predecessor belongs to the old simplex, so a global lower bound on the old density propagates with this factor. After normalizing to shares the factor is
\[
                   (1+s_n)^{d-1}\bigl(1-(d-1)s_n\bigr)
                       =1-O_d(s_n^2).
\]
Its product over the tail is strictly positive by the square sum. Thus all the normalized densities from the uniform start are bounded below by the same positive constant on the full simplex. Passing to the weak limit gives the same measure lower bound. Combining with the killed upper bound, the uniform-start limit law is equivalent to Lebesgue measure when restricted to the full interior.

## 2. Transfer from smoothing to an arbitrary deterministic start

Work on the common path space of color draws, and compare any two positive initial splits \(w,w+h\) of the *same* total at a fixed starting time, so \(\sum_j h_j=0\). On any fixed path of draws their probabilities of the next color at time \(n+1\) differ by the fixed vector \(h/T_n\). The limiting shares, wherever the first split's share path converges, also agree on that path because \(T_n\to\infty\). Condition (1) ensures this divergence.

Here is the required absolute-continuity argument on that path space. For fixed \(\varepsilon>0\) and sufficiently large starting cutoff \(N\), let \(E_{\varepsilon,N}\) be the event that the *first split's computed shares* stay above \(\varepsilon\) in every coordinate from \(N\) onward. Choose \(N\) so \(\|h\|_\infty/T_n\le\varepsilon/2\) for \(n\ge N\). Use the second split's original transition law until the first detected exit at or after \(N\), and the first split's transitions thereafter. This new law \(Q'\) agrees with the unmodified second law on \(E_{\varepsilon,N}\): for finite cylinders intersected with survival through a finite horizon their path likelihoods agree, and decreasing that survival horizon then applying the monotone class theorem gives agreement for all measurable events restricted to \(E_{\varepsilon,N}\).

Before exit, let \(p,q\) be the two next-draw probability vectors. From \(N\) onward their coordinates are bounded below by \(\varepsilon/2\), and after exit they agree. The finite prefix before \(N\) has all vectors strictly positive uniformly over its finitely many paths, since each initial mass is positive. For the finite likelihood ratio \(L\) of the first law relative to \(Q'\), the one-step conditional multiplier of its second moment under \(Q'\) is
\[
                 \sum_j p_j^2/q_j=1+\sum_j(p_j-q_j)^2/q_j .
\]
This is at most \(1+C(\varepsilon,h)T_n^{-2}\) in the tail; the finite prefix costs a finite factor. Consequently the likelihood ratios are uniformly bounded in \(L^2(Q')\), hence converge in \(L^1\) to a Radon–Nikodym density on the full path space (the limit integrates correctly on every cylinder). The reverse likelihood ratios are treated identically, since all the same lower bounds hold for \(p\). This proves mutual absolute continuity of the first and unmodified second laws restricted to \(E_{\varepsilon,N}\). Taking the countable exhaustion over small rational \(\varepsilon\) and later \(N\) gives equivalence on paths with a limiting interior share, which under either law are a.s. all the eventually interior paths. In particular these two fixed splits give equivalent limit laws on the full interior.

For the original urn, if \(\sum_n r_n^2<\infty\), condition on each finite history to the time \(N_*\) in §1. The resulting deterministic mass vector has positive coordinates. Its full-interior limit law is equivalent there to that from every positive split of the same attained total, so it is equivalent to that from a uniform mixture of such splits. Indeed equivalence for all the component measures gives both directions of null-set transfer to the mixture. The mixture satisfies the two bounds from §1, and integrating back over the finite history proves Theorem A on the full interior. If the square sum diverges, applying the one-coordinate identity
\[
  \mathbb E[X_{\infty,j}(1-X_{\infty,j})]
      =X_{0,j}(1-X_{0,j})\prod_n(1-r_n^2)
\]
to all colors shows the limit is supported on vertices. As a direct check on the lattice case, for fixed-start lattice masses at time \(n\), the same killed recursion (2) for point probabilities gives each allowed point mass \(O(T_n^{-(d-1)})\); lattice counting alone then gives the upper absolute-continuity bound even without the likelihood comparison.

For a proper face let \(S\) be its active color set, \(|S|\ge2\). Generate the indicators for whether each draw lies in \(S\) using only the two group totals, and independent uniforms to choose the color within the selected group. The first group total \(T_n^S\) is determined by the indicators and the schedule; hence, conditional on their entire sequence, the within-\(S\) mass vector follows the same single-draw urn with increments restricted to the selected subsequence. This follows directly by factoring \(W_{n,j}/T_n=(T_n^S/T_n)(W_{n,j}/T_n^S)\) for \(j\in S\); the indicator process depends on no inner draw. An outcome in the relative interior of the face has \(T_n^S/T_n\to1\), an event determined by the indicators, so the within-\(S\) total tends to infinity and its inverse-square sum along its draw times is finite by (1). If \(S\) is drawn at step \(n\) the relevant new group total is \(T_n^S\); selected pre- versus post-totals merely shift the group draw-time series by one. Under the conditioning, the restriction to positive limiting shares within \(S\) is therefore zero or equivalent to Lebesgue measure by the full-interior proof. On \(T_n^S/T_n\to1\), the within-group normalized limit equals the original coordinates. Integrating the conditional laws proves that the face law is zero or equivalent, as claimed.

## 3. Infinite-total singular examples, including full support

Let \(U_k=2^k T_0\) be the total after block \(k\), and denote its time by \(N_k\), with \(N_0=0\). Take a decreasing sequence of dyadic mesh sizes \(b_k\) which are integer powers of \(1/2\), starting with \(b_1\le1/2\) and with \(b_{k+1}\le b_k/2\). In block \(k\), give \(L_k=U_{k-1}/b_k\) consecutive increments of size \(b_k\). This is an integer and the block doubles the total exactly. Since earlier mesh sizes are integer multiples of \(b_k\), the possible shares at time \(N_k\) lie on a translated grid of mesh \(d_k=b_k/U_k\) in the simplex, with \(O_d(d_k^{-(d-1)})\) points.

At each coordinate the conditional future second moment of the martingale difference from time \(N_k\) is at most \((1/4)\sum_{n>N_k}r_n^2\). The sum has the uniform deterministic bound
\[
 \sum_{n>N_k}\frac{\sigma_n^2}{T_n^2}
       \le b_{k+1}\sum_{n>N_k}\frac{\sigma_n}{T_n^2}
       \le b_{k+1}/U_k
\]
by monotonicity of the mesh sizes and comparison to \(\int_{U_k}^\infty t^{-2}dt\). Put \(\eta_k=d_k^k\), and choose \(b_{k+1}\) so small that \(d\,b_{k+1}/(4U_k\eta_k^2)\le2^{-k}\). Conditional Chebyshev and a union bound give
\(\mathbb P(\|X_\infty-X_{N_k}\|_\infty>\eta_k)\le2^{-k}\). Borel–Cantelli puts the limit a.s. in the limsup of the grid neighborhoods of radius \(\eta_k\). For any Hausdorff exponent \(s>0\) these covers in the tail have total \(s\)-cost bounded by a constant times \(\sum_{k\ge K} d_k^{ks-(d-1)}\to0\), since \(d_k\le 2^{-k}\). Thus the limsup is a Borel set of Hausdorff dimension zero.

To check full support, for a target share vector \(\theta\) prescribe in block \(j\) color counts differing from \(L_j\theta_i\) by at most \(d\) in each coordinate, by rounding \(d-1\) counts down and giving the remainder to the last. Any finite prefix of these prescribed blocks has positive probability: each individual draw has positive probability under every finite history. On that history up to \(N_k\),
\[
 W_{N_k,i}=w_i+(U_k-T_0)\theta_i+O_d\left(\sum_{j\le k} b_j\right);
\]
the error is bounded uniformly in \(k\). Hence for any neighborhood of \(\theta\) and sufficiently large \(k\), those prefixes put the share near \(\theta\), and the conditional tail bound above gives positive conditional probability for the limit in that neighborhood. Finally \(\sigma_n\to0\), so by [Sidorova, Theorem 1.3](https://arxiv.org/pdf/1807.04844#page=3) applied to each color versus its complement, every coordinate avoids both endpoints almost surely. By [Pemantle, Theorem 3, printed p. 628](https://www2.math.upenn.edu/~pemantle/papers/timedependenturn.pdf#page=2) each has no interior atoms. In particular the vector law is nonatomic and supported in the full relative interior up to a null set. This example does not invoke the known finite-total Cantor support construction.

*Priority boundary.* Searches for the single-draw question, Chen's bounded scope, time-dependent urn densities based on initial-mass absolute continuity, and dimension-zero infinite-total schedules found no exact match. The elementary likelihood-ratio estimate is a standard type of path-space comparison, not by itself a novelty claim. We do not claim absolute continuity for all real schedules with divergent total, or necessity of (1) for a particular schedule.
