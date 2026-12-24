# Rare chains as Gaussian covariance collapses: an exact Cox limit

Let \(S=(S^X,S^Y)\) be a planar walk with independent standard Gaussian increments in its two coordinates. For the first \(n\) positions \(S_0,\ldots,S_{n-1}\), order successive points by the narrow cone
\[
                        |\Delta S^Y|\le e_n\Delta S^X,\qquad e_n>0 .
\]
Let \(L_n\) be the longest chain length. For fixed \(k\ge2\), let \(\Xi_{n,k}\) be the point measure that puts one atom at \((i_1/n,\ldots,i_k/n)\) for every \(k\)-chain \(0\le i_1<\cdots<i_k<n\).

**Theorem.** Suppose \(n^k e_n^{k-1}\to\lambda\in(0,\infty)\). Jointly with the rescaled (linearly interpolated) walk, \(\Xi_{n,k}\) converges to a Cox point process: conditional on an independent-coordinate standard planar Brownian path \(B=(X,Y)\) on \([0,1]\), the limiting point measure is Poisson with intensity
\[
 \begin{split}
 \nu_B(d\mathbf t)&=\lambda\,1_{\{t_1<\cdots<t_k\}}\,
            w_X(\mathbf t)\,\int_{\mathbb R}
                      dL_{t_1}^y(Y)\cdots dL_{t_k}^y(Y)\,dy,\\
 w_X(\mathbf t)&=\prod_{j=1}^{k-1}2(X_{t_{j+1}}-X_{t_j})_+ .              \tag{1}
 \end{split}
\]
Local time is normalized by \(\int_0^t f(Y_s)\,ds=\int f(y)L_t^y\,dy\). The limit is a finite point measure on \([0,1]^k\). In particular all first and last time coordinates of the rare chains have joint limits, by projecting this point measure; the first occurrence time is the minimum last coordinate, with a cemetery value if there is no atom.

Write \(I_k=\nu_B([0,1]^k)/\lambda\). This is finite and positive almost surely, with \(\mathbb E I_k=1/[k!\pi^{k-1}]\). The limiting distribution of \(L_n\) is concentrated on \(\{k-1,k\}\), with
\[
                \Pr(L_n=k-1)\longrightarrow\mathbb E e^{-\lambda I_k},
        \qquad \Pr(L_n=k)\longrightarrow1-\mathbb E e^{-\lambda I_k}.    \tag{2}
\]
For every fixed \(k\), if \(e_n\to0\) and \(n^k e_n^{k-1}\to0\) (respectively \(\infty\)), then \(\Pr(L_n\ge k)\to0\) (respectively \(1\)). Thus for \(e_n=n^{-a}\), \(a>1\), \(L_n\) equals \(\lfloor a/(a-1)\rfloor\) with probability tending to one when \(a/(a-1)\notin\mathbb N\). At the integer thresholds use (2) with \(\lambda=1\).

For a bivariate centered Gaussian walk ordered coordinatewise, this is the triangular covariance regime \(\rho_n=(e_n^2-1)/(e_n^2+1)\): take coordinates \((e_n S^X+S^Y,e_n S^X-S^Y)/\sqrt{1+e_n^2}\). In particular each threshold is at \(1+\rho_n\) of order \(n^{-2k/(k-1)}\). This is a fixed-\(k\) rare-chain theorem, not an exponent theorem for joint scalings in which the LIS grows polynomially.

**Prior and scope.** [Aldous (1986), Theorem 1.8 and Corollary 1.10](https://link.springer.com/content/pdf/10.1007/BF00344721.pdf#page=3) prove the precursor: for one-dimensional *lattice* walks at increasing variance the unmarked pair-repeat times converge jointly with the path to a Brownian-local-time Cox process, with instantaneous rate \(L(t,Y_t)\). Its first two-dimensional time-intersection intensity, integrated over the first time, is the unweighted pair analogue of (1). Here the lattice-equality model is replaced by continuous Gaussian thin wedges, the positive horizontal increments determine the widths, and the complete \(k\)-tuples are retained for all fixed \(k\). This does not claim Aldous's pair-Cox mechanism as new or use his theorem as a black box. The fixed positive-definite covariance result is [main P5d](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/main/projects/monotone-subsequences-of-walks/p5d-fixed-covariance.md); the [Cauchy-limit companion](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/3354ebe13de0c252aa5e91e571d1fe92b492ba41/research/major-open-problems-2026-12-16/probability/brownian-collapsing-cone-cauchy-lis-exponent.md) takes the limit of its exponents after sending the horizon to infinity, not the triangular limit here.

## 1. Gaussian rank bound and collisions among tuples

Use one planar Brownian path \(B\), with \(S_i/\sqrt n\) realized in law by \(B_{i/n}\) for each row (this coupling across rows need not match any particular original coupling). The polygonal interpolants, including the unobserved endpoint \(i=n\), converge uniformly to \(B\).

Fix \(r\) distinct candidate \(k\)-tuples. Let \(v\) be the number of distinct proposed times after merging them, in increasing order \(\tau_1<\cdots<\tau_v\). Make a graph on these times by including each successive pair of each tuple, and let \(c\) be the number of graph components. Its vertical comparisons are rows of the incidence matrix, hence of rank \(R=v-c\). They can be written as integer linear combinations of the \(v-1\) independent chronological Gaussian increments of \(Y\) with variances \(g_i=\tau_{i+1}-\tau_i\). The rank is still \(R\), since the node values are obtained from the increments and a common shift, which all rows annihilate. Choose \(R\) independent rows and an invertible integer \(R\times R\) column minor, with column set \(J\); \(|J|=R\). Condition on unselected vertical increments and on the entire horizontal path. The selected vertical differences have a conditional joint density bounded by
\[
                       (2\pi)^{-R/2}\prod_{i\in J}g_i^{-1/2},
\]
because the minor determinant has absolute value at least one. All the chains require these differences to lie in intervals of length at most \(4e_n\sup_{[0,1]}|X|\). Dropping extra constraints and taking expectations gives a uniform bound
\[
              \Pr(\text{all these chains})\le
                        C_{r,k}e_n^{\,R}\prod_{i\in J}g_i^{-1/2}.          \tag{3}
\]
We used finiteness of every fixed moment of the Brownian maximum. The same bound with a constant multiplier applies with any bounded test of the path or times.

There are finitely many ordered merge patterns for fixed \(r,k\); for each one the column set \(J\) can be fixed. On the mesh \(1/n\), summing the product bound over the earliest index and over the gaps costs \(O_{r,k}(n^v)\). Indeed an unconstrained gap variable contributes at most \(n\); for a selected gap \(j/n\) the sum of \((j/n)^{-1/2}\) over \(1\le j\le n\) is at most \(2n\). If at least one gap is at most \(u>0\), that gap's contribution is reduced by a factor at most \(C\sqrt u\) (for an unselected gap it is at most \(u\); if \(un<1\) there is no such term). The same integrability bound with \(C\sqrt u\) holds for the continuous time-simplex integral. No exclusion near endpoints \(0,1\) is needed.

At the stated scale \(n^v e_n^{v-c}=O(n^{(kc-v)/(k-1)})\). Every component contains at least \(k\) vertices. If tuples overlap, some component contains two distinct increasing \(k\)-tuples and therefore at least \(k+1\) vertices. Thus all overlapped patterns contribute \(o(1)\). For disjoint tuples \(v=rk,\ R=r(k-1)\), and discarding any configuration with a chronological gap at most \(u\) costs \(O_{r,k,\lambda}(\sqrt u)\), uniformly for all large \(n\).

## 2. Joint factorial integrals off the time diagonals

Let \(F\) be a bounded continuous test function of the whole planar Brownian path in the uniform topology. Take bounded continuous test functions \(\varphi_1,\ldots,\varphi_r\) on the compact time-tuple cube, and sum over ordered distinct atoms (indices, not locations) of \(\Xi_{n,k}\). We will show
\[
 \mathbb E\!\left[F(B)
        \sum_{\mathbf t^1,\ldots,\mathbf t^r}^{\ne}
                     \prod_{j=1}^r\varphi_j(\mathbf t^j)\right]
       \longrightarrow
        \mathbb E\!\left[F(B)
                   \prod_{j=1}^r\int\varphi_j(\mathbf t)\,\nu_B(d\mathbf t)\right].
                                                                            \tag{4}
\]
Consider first disjoint tuples with all merged gaps \(>u>0\). Denote by \(D\) the \(R\)-vector of vertical differences of the original tuple edges, now linearly independent. Conditional on \(X\), the event consists of independent-coordinate **constraints** on the vector \(D\), namely \(D_\alpha\in[-e_n(X_b-X_a)_+,e_n(X_b-X_a)_+]\) for each edge \((a,b)\); if \(X_b<X_a\) the actual event is empty, while the written interval is a singleton of vertical probability zero. The variables \(D_\alpha\) are not assumed independent. Let \(p_{\mathbf t}\) be their Gaussian density. Reparametrize the box by \(D=e_n z\).

The conditional law of \(Y\) given \(D=x\) has the explicit realization
\[
              Y(\cdot)-\operatorname{Cov}(Y(\cdot),D)\Sigma_{\mathbf t}^{-1}D
                       +\operatorname{Cov}(Y(\cdot),D)\Sigma_{\mathbf t}^{-1}x,
       \qquad \Sigma_{\mathbf t}=\operatorname{Cov}(D).
\]
Here the first two terms form an independent residual and the displayed realization may use the original Brownian \(Y\) to generate it. For the finitely many merge patterns and time configurations separated by \(u\), the covariance matrices remain uniformly nonsingular and all regressions above vary continuously in the time parameters in the uniform norm. Realize the conditioning with the same \(X,Y\). For any convergent sequence of separated parameters and \(e_n\downarrow0\), dominated convergence after the box rescaling gives the local limit
\[
 e_n^{-R}\mathbb E\bigl[F(B)1_{\text{all chains at }\mathbf t}\bigr]\ \longrightarrow\
       p_{\mathbf t}(0)
       \mathbb E\!\left[F(B)\prod_{j=1}^r w_X(\mathbf t^j)\mid D=0\right].    \tag{5}
\]
For precision, each box in the \(z\) variable can be integrated using a fixed unit cube multiplied by its side lengths; \(X\) is independent of \(D\). The integrand is bounded by a constant depending on \(u\) times \((1+\sup|X|)^R\), which is integrable. This also handles a vanishing side continuously. Consequently the convergence is uniform on each compact separated parameter region (apply the sequential argument to a hypothetical nonuniform sequence), and the right side is continuous there. A Riemann sum over the allowed mesh times, with \(n^{rk}e_n^R\to\lambda^r\), gives the separated continuous integral of (5), multiplied by \(\lambda^r\prod_j\varphi_j\). The order-pattern and gap-cut boundaries are Lebesgue null. By (3), the difference from using all tuples and all times is \(o(1)+O(\sqrt u)\). Thus it remains to identify the continuous integral with the right side of (4).

## 3. Identification by time-local-time disintegration

For \(\eta>0\), let \(p_\eta\) be the centered Gaussian kernel of variance \(\eta\). The random measures
\[
     \mu_\eta(d\mathbf t)
          =\prod_{j=1}^{k-1} p_\eta(Y_{t_{j+1}}-Y_{t_j})\,d\mathbf t
\]
on the full cube tend weakly, for almost every path, to
\(\mu(d\mathbf t)=\int_{\mathbb R}\prod_{j=1}^{k}dL_{t_j}^y\,dy\).
To see this, test first on a product \(\prod_j f_j(t_j)\) of continuous functions of times. The occupation formula in time and space changes the integrals to levels \(y_1,\ldots,y_k\), with factors \(\int f_j(t)\,dL_t^{y_j}\) and kernels \(p_\eta(y_{j+1}-y_j)\). These factors are continuous in level (integration by parts for smooth \(f_j\), then uniform approximation and bounded local time), bounded, and supported on the compact Brownian range. The change to \(y_1\) and the successive level differences gives convergence by the approximate identity. Taking the \(f_j=1\) controls total mass; uniform approximation by sums of products then proves weak convergence. The limit charges no equal-time hyperplanes, because each time-local-time factor is atomless. Thus restricting to increasing times and weighting by the pathwise continuous function \(w_X\) also gives weak convergence. This gives a measurable version of the intensity in (1). In particular its mass is finite, bounded before horizontal weighting by \((\sup_y L_1^y)^{k-1}\), since \(\int L_1^y\,dy=1\).

We give the expectation justification as it is needed for all mixed moments. Integrate \(r\) copies of the smoothed measures, weighted by \(\varphi_j w_X\) and \(F(B)\). For distinct deterministic times the vertical smoothing product is the convolution of the joint density of \(D\) with independent Gaussian noise evaluated at zero, with the conditional expectation of the path tests inserted. Since \(X\) is independent of \(Y\), its weight product is bounded in expectation by the corresponding fixed moment of \(2\sup|X|\), with an inessential factor \(2\) for the widths. The Gaussian density itself is bounded by \(C_{r,k}\prod_{i\in J}g_i^{-1/2}\), by the conditional minor argument of §1, and convolution with probability kernels does not increase this bound. This is an integrable time bound even across close encounters. At fixed distinct times, the Gaussian regression in §2 and the approximate identity give exactly the right side of (5) as \(\eta\downarrow0\). Dominated convergence therefore identifies the limit of these integrated expectations with the continuous integral obtained in §2. The same determinant bound without \(F,\varphi_j\), using \(r+1\) copies, bounds the \((r+1)\)st moments of total smoothed weighted mass uniformly. Hence the products of \(r\) smoothed integrated tests are uniformly integrable. Their pathwise weak convergence gives the right-hand side of (4), proving the identification, with no assumption on unconditional moment determinacy.

## 4. Conditional Poisson law and the plateau probabilities

The joint path/point-measure laws are tight by the first moment bound on total mass on the compact cube. For each fixed \(r\), the \(r+1\)st count moment is uniformly bounded by (3) and its sums (use finitely many factorial moments). The ordered-distinct-atom functional in (4) is continuous on finite integer point measures in the weak topology, even with repeated atom locations: by partition inclusion–exclusion it is a polynomial in integrals of products of the \(\varphi_j\). Thus (4) passes by uniform integrability to any joint subsequential limit. The limit path has the Brownian law. Continuous bounded \(F\)'s determine finite measures on the path space, so (4) identifies the conditional factorial moment measures given that path as \(\nu_B^{\otimes r}\), almost surely. One can first use a countable dense family of continuous time tests and then extend to all of them at each \(r\).

This conditional identity determines the law. For \(f\ge0\) bounded continuous on the cube, the conditional expectation of the product \(\prod_{\mathbf t\in\Xi}(1+f(\mathbf t))\), counting multiplicities, is the sum of the factorial integrals of \(f^{\otimes r}/r!\) by monotone convergence, hence \(\exp(\int f\,d\nu_B)<\infty\) for almost every path. Substituting \(f=e^{-g}-1\) for \(g\ge0\) continuous is then justified by absolute summability with \(|f|\) in place of \(f\); it gives the conditional Poisson Laplace functional. Thus every subsequential limit is the stated Cox law. Unconditional factorial moments could grow too quickly to justify this step by themselves. Uniform convergence of the interpolants to \(B\) in our coupling yields the joint walk-path version. Projections onto any of the time coordinates are continuous for weak point measures on the compact cube. Minimum or maximum such coordinates, assigning a fixed isolated cemetery value to the empty measure, also pass to the limit since convergence of integer point measures on a compact space preserves total mass eventually. The intensity gives no mass to any fixed coordinate endpoint, or to ties in a tuple.

For the normalization, a fixed \(k\)-tuple is a chain with probability \((\arctan(e_n)/\pi)^{k-1}\): successive planar Gaussian increments are independent and each angle is uniform. Thus \(r=1,F=\varphi_1=1\) gives \(\mathbb E I_k=1/[k!\pi^{k-1}]\). In particular \(I_k>0\) with positive probability. In fact positivity is almost sure: contributions from time tuples wholly inside disjoint deterministic subintervals are translation invariant in the two coordinates, independent across those intervals, and each is a positive deterministic scaling of the unit-interval functional. For an interval of length \(h\) the scale is \(h^k\) (time-local-time factors give \(h^{k/2}\), the level integral \(h^{1/2}\), and horizontal weights \(h^{(k-1)/2}\)). Infinitely many such intervals force at least one positive contribution.

If \(n^k e_n^{k-1}\to0\), the first moment proves the stated absence. If \(e_n\to0\) and \(n^k e_n^{k-1}\to\infty\), choose block length \(m_n=\lfloor e_n^{-(k-1)/k}\rfloor\). Then \(m_n\to\infty,\ m_n/n\to0,\ m_n^k e_n^{k-1}\to1\). Each block of \(m_n\) observed positions has path-relative chain law of the critical theorem and a limiting strictly positive probability of containing a \(k\)-chain. Distinct blocks use disjoint increments for their internal comparisons, so many blocks give presence with probability tending to one. At criticality for \(k\), the expected number of \((k+1)\)-chains vanishes and \((k-1)\)-chains occur with probability tending to one by the supercritical statement if \(k>2\), or trivially if \(k=2\). The limiting probability of no \(k\)-chain is the Cox void probability in (2). This proves the plateau and endpoint claims.
