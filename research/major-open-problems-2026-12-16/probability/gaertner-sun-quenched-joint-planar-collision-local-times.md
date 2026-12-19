# Quenched independence of planar collision clocks

**The Gärtner–Sun open problem.** The open problem closing §1 of [Gärtner and Sun, *Stochastic Processes and their Applications* 119 (2009), 1198–1215, DOI 10.1016/j.spa.2008.06.006, author PDF p. 3](https://arxiv.org/pdf/0711.4488#page=3) asks whether, for independent irreducible centred finite-variance planar lattice walks $X,Y_1,\ldots,Y_k$ starting at zero and with all differences $X-Y_i$ irreducible, their collision local times with $X$, including the occupation of zero by $X$, converge after division by $\log t$ to independent exponentials almost surely in the frozen paths $Y_1,\ldots,Y_k$. The answer is yes in both time conventions used in that paper.

The result also identifies the joint logarithmic-time processes and allows any choice of frozen walks and any finite graph of collision pairs with at least one unfrozen endpoint per edge. Each individual limit is the known fixed-origin process of [Nándori and Shen, Definition 1/Theorem 1 and Remarks 1–3](https://arxiv.org/pdf/1603.07587#page=2), with its own mean factor. Their fixed-origin result is prior. Gärtner–Sun Theorem 1.2 provides quenched **one-pair** marginals; [Lygkonis–Zygouras, PTRF 2024, Theorem 1.1](https://link.springer.com/article/10.1007/s00440-024-01267-3) establishes **annealed** one-horizon independence of the full family of collisions of finitely many i.i.d. simple symmetric planar walks. [The later growing-family result](https://arxiv.org/abs/2609.21937) also studies the annealed moment generating function. The new statement concerns a.s. conditioning on the entire prescribed paths and joint logarithmic-time independence, not a growing-family estimate.

## 1. Statement

Let $X^1,\ldots,X^h$ be independent irreducible centred finite-second-moment random walks on $\mathbb Z^2$, all from zero, either all discrete-time or all continuous-time with independent constant positive jump rates. Optionally add $X^0\equiv0$. Freeze the full paths of any fixed subset of the moving walks, writing $\mathcal Y$ for those paths and retaining at least one unfrozen moving walk. Let $\mathcal E$ be any finite simple set of unordered pairs of different labels, with at least one unfrozen moving endpoint in each pair. Require the difference walk of every pair to be irreducible. For $e=\{i,j\}$, put
\[
 L_e(t)=\int_{[0,t]}{\bf1}_{X^i_s=X^j_s}\,d\ell(s),\qquad
 c_e={1\over 2\pi\sqrt{\det(Q_i+Q_j)}} ,
\]
where $d\ell$ is counting measure in discrete time and Lebesgue measure in continuous time, $Q_i$ is the covariance per unit time (single-step covariance in discrete time, rate times jump covariance in continuous time), and $Q_0=0$. Discrete upper endpoints are rounded down.

For almost every $\mathcal Y$, jointly over the pairs, the conditional laws of
\[
  \left({L_e(T^s)\over\log T}\right)_{s\ge0,\ e\in\mathcal E}
\]
converge in finite-dimensional distributions to independent processes $(A_e(s))_{s\ge0}$. Each starts at zero and has independent increments, with
\[
  {\mathbb E}\exp[-\lambda(A_e(b)-A_e(a))]
       ={1+c_e a\lambda\over1+c_e b\lambda},
          \qquad 0\le a<b,\quad\lambda\ge0.               \tag{1}
\]
Thus that increment is zero with probability $a/b$ and is exponential of mean $c_e b$ otherwise. On every compact logarithmic time interval the convergence also holds in the product of the one-dimensional Skorokhod $M_1$ topologies. The original question uses pairs $\{X,0\},\{X,Y_i\}$ and $s=1$.

For example, (1) is realized by independently placing, for each $e$, a Poisson random measure on positive times $r$ and jump sizes $x$ with time intensity $dr/r$ and, conditional on $r$, an exponential jump of mean $c_e r$. The sum of jumps up to $b$ has finite expectation $c_e b$; the Laplace exponent over $(a,b]$ is $\int_a^b c_e\lambda/(1+c_e r\lambda)\,dr$. This also proves there are no fixed jump times.

## 2. Heat bounds and separation in physical time

We write $E_\mathcal Y$ for quenched expectation. All moving walks have the elementary local-limit bound
\[
      \sup_x p^i_s(x)\le C/(1+s).                         \tag{2}
\]
The two-dimensional lattice local central limit theorem applies by finite covariance, with the appropriate lattice coset in discrete time; the continuous-time version follows by the same Fourier proof with Poissonized characteristic function. Constants below can depend on the fixed family. Given the unfrozen trajectories up to $v$ and the entire frozen paths, the conditional probability of an eligible edge-collision at $s\ge v$ is at most $C/(1+s-v)$: hold the other endpoint's later position fixed, if necessary, and apply (2) to one independent unfrozen endpoint. At lag zero use probability at most one. From time zero, for every frozen realization,
\[
   E_{\mathcal Y}L_e([U^a,U^b])
           \le C\big((b-a)\log U+1\big),\qquad 0\le a\le b, \ U\ge2.   \tag{3}
\]
Here and below local time on an interval means restricting the integral.

Let $\mathbf X$ be the vector of all unfrozen walks, and let $K_t$ denote its increment law. If $v/u\to0$ and $u\to\infty$, then
\[
   {\mathbb E}\big\|K_{u-v}(\,\cdot-\mathbf X_v)-K_u\big\|_{\rm TV}
        \longrightarrow0.                               \tag{4}
\]
For a single discrete walk, the increments lie in a coset $a+\Lambda$ where the subgroup generated by support differences, $\Lambda$, has full rank (centredness and nondegenerate covariance). At time $w$ the walk is in $wa+\Lambda$. Thus, for any actual state at $v$, the two laws compared in (4) are supported in the same coset at time $u$. The uniform coset local limit estimate is $\operatorname{index}(\Lambda)\,w^{-1}\phi_Q(x/\sqrt w)+o(w^{-1})$ there, with $\phi_Q$ the centred Gaussian density of covariance $Q$. On a fixed ball of radius $M\sqrt u$, summing these errors and using uniform continuity of the Gaussian shows the total variation difference tends to zero uniformly for shifts $|x|=o(\sqrt u)$. The tails are bounded by $O(M^{-2})$ uniformly there by the second moment. Also $X_v/\sqrt u\to0$ in probability by that moment. Continuous time has only the full lattice coset because the jump law is irreducible. For the vector use the sum of the coordinate TV distances.

Consequently any fixed collection of deterministic physical windows with preceding end $v$ and next start $u$ satisfying (4) is asymptotically independent under quenched law, in the following strong sense: factorization of expectations of products of $[0,1]$ window functions has an error $o(1)$ uniform in the frozen paths and the functions. Given the past up to $v$, compare the last window's start distribution to its unconditional start distribution. The Markov future kernel cannot increase TV, the earlier factors are at most one, and the expected conditional error is bounded by (4). Induct by removing the last window. This uses the unconditioned distribution of the unfrozen walks at $v$ in the bound, not a past law tilted by previous collision observations.

## 3. Two different collisions in one narrow log window

Fix $0<\delta<a<b$, and put $J=[U^a,U^b]$. For each edge write $Z_{e,J}=L_e(J)/\log U$. For two different edges $e,f$, order their collision times as $s\le t$. For long lags $t-s\ge U^{a-\delta}$, conditional use of (2) at the two times bounds the product probability by $C/[(1+s)(1+t-s)]$. The long-lag part of the ordered mixed second moment, divided by $(\log U)^2$, is at most
\[
 C(b-a)(b-a+\delta)+o(1),                                  \tag{5}
\]
by summing or integrating $1/(1+s)$ over $J$ and $1/(1+t-s)$ from $U^{a-\delta}$ up to $U^b$. The constant is independent of the window exponents.

For short lags we instead average over the frozen paths. Since the edges are distinct, their symmetric difference contains at least two labels; at most one is the stationary origin. Choose a moving vertex in that symmetric difference. Conditional on the full paths of all other vertices, its collision probability for the edge to which it belongs is at most $C/(1+s)$ by (2), while the other edge's event is then already determined. That other edge contains a moving vertex and has marginal probability also at most $C/(1+s)$. Thus the annealed product probability is at most $C/(1+s)^2$, with no lag factor, including exactly equal times in discrete time. The expected **unscaled** conditional short-lag double occupation is at most
\[
 C(1+U^{a-\delta})\int_{s\ge U^a}(1+s)^{-2}d\ell(s)
        =O(U^{-\delta}).
\]
On each fixed geometric sequence of $U$, Markov's inequality and Borel–Cantelli show this conditional short-lag contribution tends to zero almost surely. Include the other order of the edge times. Combined with (5), this bounds the quenched limsup of the mixed second moment by $C(b-a)(b-a+\delta)$ along that sequence. The event here depends only on the walks, the countable windows and the edges, not on any Laplace parameters.

## 4. Factorization and identification

Fix positive integer $H$, take physical reference times $T_m=2^m$, and set $U=T_m^H$. In logarithmic coordinates relative to $U$, keep
\[
 J_j=[U^{a_j},U^{b_j}],\quad
 a_j=j/K+K^{-2},\quad b_j=(j+1)/K-K^{-2},
       \quad 1\le j\le K-1,\qquad K\ge3.
\]
Use integer ceil and floor where necessary. Consecutive windows have endpoint ratios tending to infinity. The total discarded logarithmic length in $[0,1]$ is $O(1/K)$, with the original initial interval from physical time zero included in (3). For a specified finite partition $0=s_0<s_1<\cdots<s_d\le H$ of the logarithmic times of interest, discard also any window meeting one of the internal or last boundaries $s_i/H$. By (3), omitting all those portions incurs a total expected normalized error $O_{d,H}(1/K)+o(1)$, uniformly in $\mathcal Y$. We may use the common probability-one set of §3 for every integer $H,K$ and these predetermined windows, with $\delta=K^{-2}$. No further exceptional sets are needed for arbitrary real slab boundaries.

Within one kept window, for nonnegative $\lambda_e$, put $h_e=1-\exp(-\lambda_e Z_{e,J})$. The first two union bounds for $1-\prod(1-h_e)$, applied first to the actual variables and then to independent copies with the same marginals, give
\[
 \left|E_\mathcal Y e^{-\sum_e\lambda_e Z_{e,J}}
                 -\prod_e E_\mathcal Y e^{-\lambda_e Z_{e,J}}\right|
 \le\sum_{e<f}\lambda_e\lambda_f
   \big(E_\mathcal Y Z_{e,J}Z_{f,J}
                  +E_\mathcal Y Z_{e,J}\,E_\mathcal Y Z_{f,J}\big).      \tag{6}
\]
The bounds follow pointwise by treating the numbers $h_e\in[0,1]$ as Bernoulli probabilities, then using $h_e\le\lambda_eZ_{e,J}$. Equations (3), (5) and the short-lag limit give a limsup $O(K^{-2})$ for (6) at fixed Laplace parameters and $H$. The factors $H$ converting $1/\log U$ to $1/\log T_m$ only rescale the fixed parameters.

Apply time-block factorization (4), then (6) in each window, and then (4) backwards within each edge/slab cell. Products of numbers in $[0,1]$ accrue at most the sum of individual factorization errors. Restoring the discarded mass uses $|e^{-x}-e^{-y}|\le |x-y|$ for $x,y\ge0$ and (3). It follows that the joint Laplace transform of all normalized incremental occupations over edges and slabs differs from the product of their individual transforms by a limsup at most $C_{\lambda,d,H}/K$. Taking $K\to\infty$ on the common set proves asymptotic factorization. The first slab may include the time-zero site in discrete time; its bounded count is immaterial.

For each eligible edge, its one-horizon limit is exponential by [Gärtner–Sun Theorems 1.1 and 1.2, PDF pp. 1–2](https://arxiv.org/pdf/0711.4488#page=1): apply Theorem 1.2 if exactly one endpoint is frozen and moving, and the usual origin local-time theorem to the difference walk if both are unfrozen or one is the fixed origin. Other frozen walks are independent of that edge. For continuous time the difference rate is the sum of endpoint rates and its jump covariance is the rate-weighted average; the factor $c_e$ is therefore exactly the one in their conventions. At time $T^s$ with normalization $\log T$, the limiting Laplace transform is $(1+c_e s\lambda)^{-1}$ for every $s>0$. Now factorize the transform at logarithmic time $b$ into the transforms at time $a$ and over the incremental slab from $a$ to $b$. The former tends to a strictly positive limit, so the latter tends to their ratio (1). Laplace uniqueness then proves the stated joint finite-dimensional limits along $T_m$.

For general $T$ between $T_m$ and $T_{m+1}$, monotonicity and (2) bound the expected absolute difference between the two normalized levels at any fixed $s$ by $O_{s}(1/\log T_m)$, uniformly in $\mathcal Y$: the extra physical interval has log-length at most $s\log2$, and the normalizations have ratio $1+O(1/\log T_m)$. The same then holds for differences of levels. This completes the almost-sure quenched distributional claim at all times.

Finally, on $[0,H]$ each coordinate process is nondecreasing. By (3), terminal levels are tight, and the initial and final increments across intervals of length $\eta$ are at most $C_H\eta+O(1/\log T)$ in quenched first moment. The interior $M_1$ oscillation modulus of a nondecreasing function is zero. These verify the usual scalar $M_1$ tightness criterion [Whitt, *Stochastic-Process Limits*, Theorem 12.12.3, as also applied by Nándori–Shen, PDF p. 4](https://arxiv.org/pdf/1603.07587#page=4). Finite-product tightness and the finite-dimensional limits with no fixed jumps identify the claimed product-topology limit. This is not a $J_1$ claim; discrete jump sizes vanish and the continuous-time approximants are continuous.
