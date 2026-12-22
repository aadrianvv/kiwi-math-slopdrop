# Stochastic heat equation at Pinsky’s critical increasing-subsequence scale

Research manuscript. Independently checked internally; not externally refereed. Same Pinsky package as the elementary sharp-threshold note, but with the full critical crossover law.

## 1. Statement and provenance

Let \(Z_{n,k}\) count increasing subsequences of length \(k\) in a uniformly random permutation of \([n]\). Let \(k/n^{2/5}\to\theta\in(0,\infty)\), and write \(\beta=2^{-1/4}\theta^{5/4}\). Let \(u_\beta(t,x)\) be the Itô solution of
\[
\partial_tu=\tfrac12\partial_x^2 u+\beta u\,\xi,\qquad
u(0,\cdot)=\delta_0 ,
\]
with real space-time white noise. Put \(p_t(x)=(2\pi t)^{-1/2}\exp(-x^2/(2t))\) and \(\mathcal Z_\beta=u_\beta(1,0)/p_1(0)\). Then
\[
\frac{Z_{n,k}}{\binom nk/k!}\ \Rightarrow\ \mathcal Z_\beta . \tag{1}
\]
If \(P_n\) and \(Q_{n,k}\) are the uniform and Pinsky planted laws, then
\[
d_{\rm TV}(P_n,Q_{n,k})\longrightarrow
1-\mathbb E\min(1,\mathcal Z_\beta)
=\tfrac12\mathbb E|\mathcal Z_\beta-1|\in(0,1). \tag{2}
\]
In particular (2) identifies the full window rather than just detecting it with one statistic. The normalized second moments also converge to the second moment of the displayed limit. We do not make an assertion about moments of order \(>2\).

For antecedents see [Pinsky 2006, Proposition 1 and Theorem 1](https://arxiv.org/pdf/math/0407353v2#page=4) for the likelihood identity and second-moment scale, [Pinsky 2007](https://arxiv.org/abs/math/0604067) for the prior \(4/9\) nonconcentration scale, and [Hossein–Starr 2023](https://arxiv.org/abs/2301.00125v3) for generating functions of the second moment in the same permutation problem. The continuum law and chaos technology are of course known: [Alberts–Khanin–Quastel](https://arxiv.org/abs/1202.4398) for directed polymers and [Cosco](https://arxiv.org/abs/1804.09571) for Brownian polymers in Poisson environment. Neither model starts from these fixed-length increasing subsequence counts. Targeted primary searches directly on Pinsky's model, critical \(2/5\) and the chaos/SHE terms did not locate a previous critical law here.

## 2. Poisson chaos and bridge kernels

Realize permutations by ranking the coordinates of iid uniform points in the unit square. First replace their number by a Poisson variable of mean \(n\), so the point process \(\Pi\) has intensity \(n\) on the square. Write \(Z_k^{\rm Poi}\) for the chain count (one count per coordinatewise strictly increasing ordered tuple, not per enumeration) and \(L^{\rm Poi}=(k!)^2 Z_k^{\rm Poi}/n^k\). In particular its mean is one.

For \(r\le k\) marked points with both coordinates increasing, let \(x_0=y_0=0,\ x_{r+1}=y_{r+1}=1\), and write \(\Delta x_i=x_{i+1}-x_i,\ \Delta y_i=y_{i+1}-y_i\). Define
\[
\rho_{k,r}=(k!)^2\!\!\sum_{a_0+\cdots+a_r=k-r}\ \prod_{i=0}^r
               \frac{(\Delta x_i\Delta y_i)^{a_i}}{(a_i!)^2},\tag{3}
\]
and zero off coordinatewise order. This is the ordered factorial density of the \(r\)-point subtuples of the planted \(k\)-chain obtained by pairing the orders of two independent \(k\)-samples from \([0,1]\). Indeed that full chain has joint density \((k!)^2\) on the region of both strict orders, and integrating unselected points in the \(r+1\) gaps gives (3). The same integration proves the compensated Poisson expansion of \(L^{\rm Poi}\): the coefficient kernel at ordered chaos level \(r\ge1\), for noise \(\Pi-n\,dx\,dy\), is \(n^{-r}\rho_{k,r}\). Explicitly, expand the \(k\)-fold factorial integral of the order indicator into compensated factorial integrals and Lebesgue factors. A choice of the \(r\) retained slots has exactly one list of gap sizes \((a_i)\), and their Lebesgue integrations give (3); since the marked slots stay ordered there is no further factorial. This expansion follows on simple functions supported on disjoint cells by multiplying \(\Pi=\widetilde\Pi+n\,dx\,dy\); approximate in the finite-square factorial \(L^2\) spaces. There are no contractions because distinct slots in the factorial integral use disjoint point labels. Equivalently the standard symmetric Poisson U-statistic expansion gives the same formula upon restricting the \(r!\) orderings to the ordered integral.

Use coordinates \(s=(x+y)/2,\ z=\sqrt{k/2}(x-y)\). Their inverse Jacobian is \(J_k=\sqrt{2/k}\). The transformed square lies in \((0,1)\times\mathbb R\). Define the deterministic ordered-time kernel \(G_{k,r}=(J_k/k)^r\rho_{k,r}\) in these coordinates, extended by zero. Let \(W_n\) be the compensated transformed Poisson process divided by \(\sqrt{nJ_k}\), extending it independently outside the transformed square with the same Poisson intensity \(nJ_k\) before compensation. For integrals of ordered kernels write \(\mathcal I_r^{(n)}\); their \(L^2\) isometry has no \(r!\) on this ordered-time region, and distinct levels are orthogonal. We obtain
\[
L^{\rm Poi}=1+\sum_{r=1}^k \beta_n^r\,\mathcal I_r^{(n)}(G_{k,r}),\qquad
\beta_n=2^{-1/4}\frac{k^{5/4}}{\sqrt n}. \tag{4}
\]
For Gaussian white noise use the same ordered convention with \(\mathcal I_r\). If \(s_0=0,s_{r+1}=1,z_0=z_{r+1}=0\), define
\[
g_r(\mathbf s,\mathbf z)=
{\bf1}_{0<s_1<\cdots<s_r<1}\,\frac{\prod_{i=0}^r p_{s_{i+1}-s_i}(z_{i+1}-z_i)}{p_1(0)} .
\tag{5}
\]
This is the standard Brownian-bridge joint density in the spatial variables.

The measures \(G_{k,r}\,d\mathbf s\,d\mathbf z\) converge weakly for fixed \(r\) to the measures with densities \(g_r\). To see this, by (3) the former are the expected ordered \(r\)-subtuple measures of the transformed paired order statistics, divided by \(k^r\). Represent each uniform order-statistic vector by partial sums of \(k+1\) iid mean-one exponential variables divided by their total. Donsker's theorem, centering by \(j/(k+1)\), makes the interpolated, \(\sqrt k\)-scaled deviations converge in distribution to a standard Brownian bridge, independently for the two samples. Equivalently this follows by subtracting \(s\) times the final centered exponential sum in the usual functional CLT. Thus the interpolated transformed longitudinal coordinates converge uniformly to \(s\), and the transverse coordinates to the difference of independent standard bridges divided by \(\sqrt2\), itself a standard bridge. Riemann sums over \(r\) ordered indices divided by \(k^r\) converge, for each bounded continuous test and continuous limiting paths, to the integral over ordered times evaluated on that bridge (use uniform convergence under a Skorokhod coupling). Take expectations by bounded convergence. This gives the claimed weak measure limit, with the time-diagonal null.

## 3. Exact kernel norms and uniform chaos summability

Using the Dirichlet integral for the increments in each set of ordered coordinates,
\[
\|G_{k,r}\|_2^2
 = (J_k/k^2)^r\frac{(k!)^4}{((2k-r)!)^2}\,A(k-r,r),\qquad
 A(N,r)=\sum_{\substack{\sum_i a_i=\sum_i b_i=N\\a_i,b_i\ge0}}
                  \prod_{i=0}^r\binom{a_i+b_i}{a_i}^2 . \tag{6}
\]
For completeness both estimates needed for this Pinsky coefficient follow directly. Given \(s_i=a_i+b_i\) with \(\sum s_i=2N\), the inner sum in \(A\) equals
\[
\left(\prod_i\binom{2s_i}{s_i}\right)
            \mathbb P\Big(\sum_i V_i=N\Big),\qquad
   \mathbb P(V_i=a)=\binom{s_i}{a}^2/\binom{2s_i}{s_i},
\tag{7}
\]
with independent hypergeometric \(V_i\). Indeed Vandermonde gives the normalization in each factor. The maximum atom of each \(V_i\) is at most \(C/\sqrt{s_i+1}\) by the central binomial bounds; convoluting cannot increase any one such maximum. Choose the largest \(s_i\) to bound the probability by \(\min(1,C\sqrt{(r+1)/(N+1)})\). With \(N=k-r\), \(1\le r\le k\), this is at most \(C_0^r/\sqrt k\): separate \(r\le k/2\) and \(r>k/2\). Set \(c_s=4^{-s}\binom{2s}{s}\), so \(\sum_{s\ge0}c_s z^s=(1-z)^{-1/2}\). The convolution sum of the \(\prod c_{s_i}\)'s at \(2N\) is \(\Gamma(2N+(r+1)/2)/[\Gamma((r+1)/2)(2N)!]\). The gamma ratio in the numerator over \((2N)!\) is \(\le(2k+1)^{(r-1)/2}\), by writing the exponent as an integer plus \(\delta\in[0,1)\), using the gamma recurrence and \(\Gamma(x+\delta)\le \Gamma(x)x^\delta\) by log convexity. Hence
\[
A(k-r,r)\le \frac{C_1^r16^{k-r} k^{r/2-1}}{\Gamma((r+1)/2)},\qquad
\|G_{k,r}\|_2^2\le\frac{C_2^r}{\Gamma((r+1)/2)}
\quad(1\le r\le k). \tag{8}
\]
In the second inequality use \((k!)^4/((2k)!)^2\le C k16^{-k}\) and \((2k)!/(2k-r)!\le(2k)^r\) in (6).

For fixed \(r\), (7) also gives the exact asymptotic
\[
A(N,r)\sim 16^N\frac{2^{r/2}}{\sqrt{\pi}\,\Gamma((r+1)/2)}\,N^{r/2-1}. \tag{9}
\]
For \(r=0\) this is the central binomial asymptotic. For \(r\ge1\), put \(D=2N\). On compositions with all \(s_i\ge\delta D\), the exact hypergeometric mass in (7), by Stirling uniformly for \(v-s_i/2=O(\sqrt D)\), satisfies
\[
\sqrt D\,\mathbb P(V_i=v)
=(1+o(1))\frac{2}{\sqrt{\pi(s_i/D)}}\exp\!\left[-4\frac{((v-s_i/2)/\sqrt D)^2}{s_i/D}\right].
\]
The uniform convolution Riemann sum gives \(\sqrt D\,\mathbb P(\sum V_i=N)\to 2/\sqrt\pi\), since the centered Gaussian variances add to \(\sum_i(s_i/D)/8=1/8\). To justify extending the compact spatial Riemann sums, if a given \(V_i-s_i/2\) has magnitude \(>B\sqrt D\), its probability of contributing to the specified total is at most \(C_{\delta,r}D^{-1/2}\mathbb P(|V_i-s_i/2|>B\sqrt D)\), using the maximum atom of any one of the other variables. The hypergeometric variance is \(O(D)\), so the discarded total, multiplied by \(\sqrt D\), is \(O_{\delta,r}(B^{-2})\). The shifts of the unit lattices by \(s_i/2\) are harmless in the Riemann sum: their total \(D/2\) is an integer, and the last variable is evaluated on its own lattice when the other values are fixed. Uniformity of the compact Gaussian Riemann sums follows from \(s_i/D\in[\delta,1]\).

Now \(\prod c_{s_i}\sim \pi^{-(r+1)/2}D^{-(r+1)/2}\prod (s_i/D)^{-1/2}\) on these compositions. Their sum asymptotic is its simplex Riemann integral times \(D^r\). Compositions with some \(s_i<\delta D\) contribute at most
\[
 C_r\,16^N D^{-1/2}D^{r/2-1}\sqrt{\delta D+1}
\]
to \(A(N,r)\): use the maximum-atom bound \(C_r/\sqrt D\) and first sum over the \(r\) remaining \(s_j\)'s via the coefficient of \((1-z)^{-r/2}\) at \(D-s_i\), then \(\sum_{s_i<\delta D}c_{s_i}\le C\sqrt{\delta D+1}\). This is a vanishing relative bound as \(\delta\downarrow0\). The Dirichlet integral of \(\prod (s_i/D)^{-1/2}\) over the unit simplex is \(\pi^{(r+1)/2}/\Gamma((r+1)/2)\), proving (9).

Substitution into (6) gives \(\|G_{k,r}\|_2^2\to 2^{-r}\sqrt{\pi}/\Gamma((r+1)/2)\) for each fixed \(r\). This equals \(\|g_r\|_2^2\) exactly: square each heat kernel in (5) using \(p_t^2=(2\sqrt{\pi t})^{-1}p_{t/2}\), convolute over the gap positions, and integrate the remaining \(\prod(\Delta s_i)^{-1/2}\) over ordered times. The weak measure limit in §2, (8), and density of compactly supported continuous tests in \(L^2\) now give weak \(L^2\) convergence for each \(r\); equality of the norms in the limit upgrades it to strong \(L^2\). This avoids assuming a pointwise local limit for the factorial densities near short time gaps.

## 4. Gaussian chaos limit, fixed size, and total variation

The normalized noises \(W_n\) on finitely many bounded disjoint measurable sets converge to independent Gaussian white-noise values, since \(nJ_k\to\infty\) and counts there are independent Poisson. This gives convergence of any finite collection of ordered multiple integrals of simple tensors on separated time intervals: they are products of such values, and one can refine the sets to a common disjoint partition. These simple tensors span a dense subspace of the ordered-time \(L^2\) kernels (first stay away from coincident times and truncate space). By the uniform \(L^2\) isometries and the strong kernel convergence, the first any fixed number of terms in (4) converge jointly to \(\beta^r\mathcal I_r(g_r)\). By (8) and orthogonality, the squared \(L^2\) tails are uniformly bounded by the tail of \(\sum_{r\ge1} (C_2\sup_n\beta_n^2)^r/\Gamma((r+1)/2)\), a convergent series. Therefore \(L^{\rm Poi}\Rightarrow 1+\sum_{r\ge1}\beta^r\mathcal I_r(g_r)\). The last series is exactly \(\mathcal Z_\beta\) by iterating the mild stochastic heat equation from point mass initial data; its \(L^2\) convergence at this point also follows from the computed kernel norms. Its mean is one, and its variance is positive for \(\beta>0\) already from the first term. Nonnegativity also follows directly as a weak limit of the positive likelihoods.

To remove Poissonization, couple \(M\sim\operatorname{Poi}(n)\) independent of one infinite sequence of iid uniform square points, using respectively the first \(M\) or \(n\) points. Let \(d_n=\lfloor n^{11/20}\rfloor\). With probability tending to one \(n-d_n\le M\le n+d_n\) by Chebyshev. On that event monotonicity of chain counts in the underlying set bounds the absolute difference between the two counts by the difference between the counts at \(n+d_n\) and \(n-d_n\), with the same \(k=k_n\). The latter nonnegative difference has expectation \(o(n^k/(k!)^2)\): its two means are \((n\pm d_n)_k/(k!)^2\), and both numerators divided by \(n^k\) converge to one since \(kd_n/n+k^2/n\to0\). Markov and the same normalization comparison for the fixed-size mean transfer the convergence in distribution to (1).

The fixed-size second moments have the same limits as the Poissonized ones. Indeed, expand the raw second moment by ordered pairs of candidate chains and their overlap size \(r\). For each overlap pattern, the expected term is a nonnegative order-region integral times \((n)_{2k-r}\) for the fixed-size model and times \(n^{2k-r}\) for the Poissonized model; this follows by assigning distinct point labels to the union of the two chains. Their ratio tends to one uniformly in \(0\le r\le k\) since \(k^2/n\to0\), and the ratio of the two count normalizations tends to one as well. The Poissonized second moment converges by (8), orthogonality and the fixed-level norm limits, giving the assertion.

Finally Pinsky's exact likelihood identity is \(dQ_{n,k}/dP_n=Z_{n,k}/\mathbb EZ_{n,k}\). Thus the complement of total variation is the expectation of this likelihood capped at one, a bounded continuous statistic on nonnegative variables, and (1) yields (2). The limit's mean is one and variance is positive, so the limiting distance is positive; its nonnegativity and positive mean also imply \(\mathbb E\min(1,\mathcal Z_\beta)>0\), making the distance strictly less than one.
