# A geometric Lindeberg condition for random-hull projection volumes

Research addendum to [the log-concave variance formula](VARIANCE.md), abbreviated V. We use its assumptions, notation and conclusions, including the freedom to take a sampling law $\nu$ within a fixed factor $B$ of a log-concave reference law $\mu$ and any nonzero finite positive projection mixture $\omega$. Both the laws and the mixture can depend on the sample size, with $d\ge2$ and $B$ fixed. Let $d_{\rm K}$ denote Kolmogorov distance.

## 1. Results

With $u=1/n$, put
$$
   s^2=n\int A_u^2\,d\mu,\qquad a_0(x)=A_u(x)/s,\qquad
   \Lambda=n\int a_0(x)^2\min(1,a_0(x)^\eta)\,d\mu(x).
$$
Here $A_u$ is the geometric function in V (1), and $\eta\in(0,1]$ is dimensional, chosen in §2. We have $s>0$ for large $n$, also clear from the lower bound in §5.

**Theorem.** For the iid and the Poisson model, uniformly for sufficiently large $n$ depending only on $d,B$,
$$
 d_{\rm K}\left(
     \frac{F(P_n)-\mathbb E F(P_n)}{\sqrt{\operatorname{Var} F(P_n)}},
                   N(0,1)\right)\le C_{d,B}\Lambda^{1/(96d)} .
 \tag{1}
$$
Consequently the sufficient condition for a CLT is
$$
      n\int a_0^2\,\mathbf1_{\{a_0>\epsilon\}}\,d\mu\to0
                              \quad\text{for every }\epsilon>0 .
 \tag{2}
$$
Indeed $n\int a_0^2\,d\mu=1$ and (2) is equivalent to $\Lambda\to0$. There is no necessity assertion and the rate exponent is not optimized.

**Radial corollary.** Under the radial reference assumption of V, with its notation $\delta,G$, the right side in (1) is at most
$$
             C_{d,B}\left(\delta^{(d-1)/2}
                    \frac{\|G\|_\infty}{\|G\|_2}\right)^{\eta/(96d)}
 \tag{3}
$$
after a change of constant. In particular every intrinsic volume $V_j$, $1\le j\le d$, and every nonzero nonnegative linear combination of them has a CLT, with error $O_{d,B}(\delta^{c_d})=o(1)$, for some $c_d>0$. The whole vector standardized coordinate by coordinate is asymptotically Gaussian in bounded-Lipschitz distance with its own correlation matrix, not assumed uniformly nonsingular. No convergence of the matrix is required.

For context, [Fodor–Grünfelder](https://arxiv.org/abs/2508.21392) give intrinsic-volume CLTs for beta polytopes, including parameters outside our scope, and [Grote](https://arxiv.org/abs/1808.09779) states CLTs for generalized Gamma polytopes. [Pafis–Pandis](https://arxiv.org/pdf/2608.21663#page=4) give lower variance estimates for full-support radial log-concave laws. Here no specific radial profile, unboundedness assumption or smoothness is needed for the corollary. The criterion itself requires no radial hypothesis.

## 2. Operator and increment bounds

One strengthening of V (6) is needed:
$$
            \sup_{t>0}\|T_t\|_{L^{2+\eta}(\mu)\to L^{2+\eta}(\mu)}
                                  \le C_d .
 \tag{4}
$$
We use two preceding kernel estimates. For a convex body $K$ let $v_K(x)$ be depth in **volume units**, $q(x,y)=v_K((x+y)/2)$ and $R^K_h(x,y)$ the indicator of a common cap of volume at most $h$. Write $U_h$ for the operator with kernel $R^K_h/h$ on Lebesgue measure in $K$. For some $0<\gamma<1$,
$$
 \|(h/v_K)^\gamma U_h\|_{2\to2}\le C_d,\qquad
            U_h\mathbf1(x)\le C_d (h/v_K(x))^{d-1}.
 \tag{5}
$$
For the first assertion use the [midpoint gain (A2)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/2c4901063d72edfc30d99fa1556b6fc3892ebbc3/research/random-hull-mixed-gaussian/MIXED-TV.md): its kernel $q^{-1}(q/v_K(x))^\gamma$ dominates the weighted kernel because $q\le h$ on common caps. For the second, by [the Macbeath region bounds (4)–(5)](https://github.com/aadrianvv/kiwi-math-slopdrop/blob/bf5420c06a19073eefddb28db46e9990d4a23128/results/discrete-geometry-and-tilings/r285-random-hull-affine-limits/LOCAL-ESTIMATES.md) all such $y$ together lie in an $O_d(h/v_K(x))$ dilate of the symmetric region at $x$, which has volume at most $2v_K(x)$. These estimates are unchanged by scaling volume units.

Set $p_0=2+2\gamma/(d-1)$. Jensen or Hölder gives
$$
   |U_h g|^{p_0}\le(U_h\mathbf1)^{p_0-2}
                           (U_h |g|^{p_0/2})^2 .
$$
Integrating with (5) proves a uniform $L^{p_0}$ bound for $U_h$. To treat $T_t$ use the density blocks $S_i,S_l$ of V §2, $k=\max(i,l)$, $K=K_k$, $h=e^k t/M$ in its notation. On this block $R_t\le R^K_h$ and the logarithmic weight is at most $C_d(2+|i-l|)^d$. Passing to Lebesgue measure on both sides of the $L^{p_0}$ estimate introduces a factor bounded by
$$
        \frac ht\sup_{x\in S_i,\ y\in S_l}
                  f(x)^{1/p_0} f(y)^{1-1/p_0}
                              \le C e^{|i-l|}.
$$
This gives at most exponential growth of the block norm. Its $L^2$ norm decays exponentially by V §2. Interpolate the two estimates sufficiently near $2$ to retain exponential decay at some $2+\eta\le3$. Summing by fixed block difference proves (4).

Use now the Poisson model with configuration $\mathcal P$, and write
$$
        W=(F(P_n)-\mathbb EF(P_n))/\sigma,\qquad
                   \sigma^2=\operatorname{Var} F(P_n)\asymp s^2.
$$
Write $D_x W$ for the increment on adding $x$ and put $H(x)=\|D_x W\|_{L^8(\mathcal P)}$. For $1\le M_0\le n$ put $\tau=M_0/n$ and let $D_x^\tau W$ retain only the increment pyramids of V §4 with exterior halfspace of $\mu$-mass $\le\tau$, plane by plane. In particular
$$
  0\le D_x^\tau W\le D_xW,\qquad
  D_x^\tau W\text{ depends only on }\mathcal P\cap B_\tau(x),\quad
  B_\tau(x)=\{y:R_\tau(x,y)=1\}.
 \tag{6}
$$
Indeed for each fixed plane, almost surely the projected sample is in general position. Each contributing base is determined by a $j$-tuple, with the halfspace side chosen toward $\pi_E x$; both the tuple and any point invalidating emptiness lie in $B_\tau(x)$. For $j$ old points the tuple itself gives the single base and fewer points give zero. The visible pyramids have disjoint interiors by following segments from the inserted point up to first contact, ignoring lower-dimensional intersections. These tuple tests are measurable, using projections and finite linear systems; use zero on degeneracies of the defining tuple. Fubini suffices for almost every $x$ and almost every plane under $\omega$, also for atomic $\omega$.

From V §4–§5 we have
$$
 \begin{split}
         n\int H^2\,d\nu &\le C,\qquad
 n\int H^2\min(H,1)\,d\nu\le C\Lambda,\\
         n\int\|D_x W-D_x^\tau W\|_2^2\,d\nu(x)&\le C e^{-c M_0}.
 \end{split}\tag{7}
$$
Here and below constants can depend only on $d,B$. To verify these claims, V (13) holds equally for the $L^8$ increment norm. In its proof apply Hölder with the grid event and the sixteenth moment of the vertex-radius factor in V (12); exponential decay is retained with changed constants. Thus $H$ is bounded by a positive linear operator applied to $a_0$, with uniformly bounded norms on both $L^2(\mu)$ and $L^{2+\eta}(\mu)$, by V (6), (4), and summability of the dyadic coefficients. For the discarded increment use only bins with upper endpoint at least $\tau$; the norms then include a factor $C e^{-c M_0}$. For the middle bound in (7) split $a_0$ at one, using the $L^{2+\eta}$ bound for $a_0\le1$ and $L^2$ for $a_0>1$. Indeed $(b+c)^2\min(b+c,1)\lesssim b^{2+\eta}+c^2$ for $b,c\ge0$. This proves (7).

## 3. Local overlap and the Poisson covariance identity

For a square-integrable configuration functional $G$ used below put
$$
 JG(\mathcal P)=\int_0^1\mathbb E[G(\mathcal P_v)\mid\mathcal P]\,dv ,
$$
where $\mathcal P_v$ retains each point independently with probability $v$ and adds an independent Poisson process of intensity $(1-v)n\nu$. This operation contracts every $L^p$, $p\ge1$, and preserves dependence on a specified region. Write $J_x=J(D_x W)$. For bounded smooth $f$,
$$
       \mathbb E[W f(W)]= n\int
           \mathbb E[(f(W+D_xW)-f(W))J_x]\,d\nu(x).
 \tag{8}
$$
It also holds for $f(w)=w$. In fact, differentiate the expected product of $f(W)$ and $W$ evaluated on two Poisson configurations sharing intensity $v n\nu$, each with independent remainder $(1-v)n\nu$. The derivative from adding a shared point minus the derivatives for the two separate points is the product of the two increments, integrated against $n\nu$. Integrate from zero (independent) to one (identical) and condition on the first configuration. These differentiations follow termwise by the finite-intensity Poisson series: conditional on counts the functionals have moments of each fixed order bounded polynomially in the counts, by maximum sample norm bounds as in V §5.

In particular
$$
                K=n\int D_x W\,J_x\,d\nu(x),\qquad \mathbb E K=1 .
$$
For $0<\epsilon\le1$ let $\widetilde K$ be the analogous integral over $\{H\le\epsilon\}$ with both increments replaced by $D_x^\tau W$, including in $J_x$. By (7), contraction and Cauchy–Schwarz,
$$
                \mathbb E|K-\widetilde K|
                           \lesssim \Lambda/\epsilon+e^{-c M_0}.
 \tag{9}
$$
We claim that
$$
                   \operatorname{Var}\widetilde K\lesssim M_0\epsilon.
 \tag{10}
$$
For this step we need no uniform bound on the number of neighboring caps. Write $Y_x$ for the truncated product including the indicator in $\widetilde K$ and put $b(x)=H(x)^2\mathbf1_{\{H(x)\le\epsilon\}}$. Then $\|Y_x\|_4\le b(x)$ and $Y_x$ depends only on $B_\tau(x)$. In $Y_x$ replace the Poisson input on $B_\tau(x)\cap B_\tau(y)$ by an independent copy, obtaining a variable independent of $Y_y$ and with the same law as $Y_x$. No change occurs if both versions of this restriction are empty. Hence Hölder gives
$$
  |\operatorname{Cov}(Y_x,Y_y)|\lesssim b(x)b(y)
                  [n\nu(B_\tau(x)\cap B_\tau(y))]^{1/2}.
$$
Now $n\int b\,d\nu\lesssim1$. Integrating this covariance bound against $n^2\,d\nu(x)d\nu(y)$ and applying Cauchy–Schwarz gives an upper bound of order
$$
  \left(n^3\int\left(\int R_\tau(x,z)b(x)\,d\nu(x)\right)^2
                                                   d\nu(z)\right)^{1/2}
       \lesssim\left(n^3\tau^2\int b^2\,d\nu\right)^{1/2}
       \lesssim M_0\epsilon .
$$
Here symmetry and V (6) bound the overlap operator, using comparability of $\nu,\mu$. This proves (10).

Since $n\int a_0^2\,d\mu=1$, at least half of this integral with factor $n$ comes from $a_0\ge(2n)^{-1/2}$. Thus $c n^{-\eta/2}\le\Lambda\le1$. Use $M_0=\Lambda^{-1/4}$, $\epsilon=\Lambda^{1/2}$ in (9)–(10), valid for large $n$. We obtain
$$
                           \mathbb E|K-1|\lesssim\Lambda^{1/8}.
 \tag{11}
$$

## 4. Normal approximation

For a function $f$ with bounded first and second derivatives, the first-order Taylor error at increment $h$ is at most the smaller of $\|f''\|_\infty h^2/2$ and $2\|f'\|_\infty|h|$. In (8) use the quadratic bound for $H(x)\le1$, the linear bound otherwise. By Hölder, (7) and (11),
$$
   |\mathbb E[f'(W)-W f(W)]|
       \lesssim \Lambda^{1/8}\|f'\|_\infty
                  +\Lambda(\|f''\|_\infty+\|f'\|_\infty).
 \tag{12}
$$
For the normal comparison take $Z$ standard Gaussian, and let $h$ be a bounded smooth test function with bounded first three derivatives. Put
$$
     f(w)=-\int_0^\infty e^{-t}
          \mathbb E h'(e^{-t} w+\sqrt{1-e^{-2t}} Z)\,dt .
$$
Then $f'-wf=h-\mathbb Eh(Z)$: differentiate the expectation of $h$ along the same interpolation, use Gaussian integration by parts and integrate in $t$. We have $\|f'\|_\infty\le\|h''\|_\infty$ and $\|f''\|_\infty\le\|h'''\|_\infty$. Use smooth upper and lower approximants to a half-line indicator with transition length $\rho=\Lambda^{1/24}$, obtained by translating and scaling a fixed smooth cutoff. The derivative bounds are $O(\rho^{-k})$ at orders $k=1,2,3$, and the error in the Gaussian expectation is $O(\rho)$. Equation (12) gives
$$
                         d_{\rm K}(W,Z)\lesssim\Lambda^{1/24}.
 \tag{13}
$$

## 5. Transfer to a fixed count, including variance

Here $n$ is an integer. The transfer uses a larger deterministic wet region only at this stage. We first record a crude uniform polynomial control in units of the statistic on the reference level body $K_1$ of V. For each fixed $p\ge1$,
$$
       \|F(P_n)\|_p\lesssim_{d,B,p}(1+n)^{1/p} F(K_1),\qquad
                              s\gtrsim n^{-C} F(K_1).
 \tag{14}
$$
For the upper bound use John coordinates of $K_1$ and the largest sample radius there (zero on the empty sample). In original coordinates the hull is contained in a translate of the corresponding dilate of $K_1$; the projection volumes are bounded by those of $K_1$ times one plus the $d$th power of that radius. Use the sum of the $dp$-powers and V (5). For the lower bound, for each plane use V (8) at $t=1$. The resulting $Q_i'$ has projected volume at least $c n^{-C}|\pi_E K_1|_j$ and $\mu$-mass $\gtrsim1/n$, giving the corresponding lower bound on $\int A_u^E\,d\mu$. Integrate over planes, then apply Cauchy–Schwarz to obtain (14).

Let $S=W_{C_0\log n/n}$ denote the wet region of V (6), and $w=\nu(S)\lesssim(\log n/n)^{1/d}$. The hull in either model equals the hull of its points in $S$ except with probability at most $n^{-D}$, for any fixed prescribed $D$ if $C_0$ is large enough. Indeed a full-dimensional hull has each vertex on a facet. For a vertex outside $S$ the exterior halfspace of any incident facet has $\nu$-mass at least $C_0(\log n)/(Bn)$. For iid samples use at most $2\binom nd$ tests of the hyperplanes of defining $d$-tuples; conditional on the tuple the remaining points must miss the open side. For the Poisson case condition on the count between $n/2$ and $2n$, paying only an exponentially small exceptional probability. General position holds almost surely in either model. This proves the assertion.

In both models normalize **temporarily** with the full Poisson mean and standard deviation as in $W$. Denote the normalized statistic calculated on just the points in $S$ by $W^S$ (same centering). By (14), V (2) and the exceptional probability estimate, with $D$ large enough,
$$
                         \|W-W^S\|_2\le n^{-3}
 \tag{15}
$$
in either model: use Cauchy–Schwarz with the fourth moment, noting that deleting points decreases the unnormalized statistic.

The likelihood ratio on the restricted configurations, iid relative to Poisson, is at most $1+C(w+1/n)$ uniformly. Indeed at restricted count $k$ it is
$$
     \frac{\Pr\{\operatorname{Poisson}(n(1-w))=n-k\}}
                           {\Pr\{\operatorname{Poisson}(n)=n\}},
$$
interpreted as zero for $k>n$. This follows by conditioning the full Poisson count on being $n$; Stirling's formula at the mode gives the bound for $w\le1/2$. Thus the total variation error on the restriction is $O(w+1/n)$. By (13), the exceptional probability bound and (15), in the iid model
$$
          d_{\rm K}(W,Z)\lesssim \xi,\qquad
                   \mathbb E W^2\le 1+C\xi,\qquad
          \xi=\Lambda^{1/24}+w+1/n .
$$
The moment upper bound uses the **upper likelihood ratio**, not just total variation, on $(W^S)^2$ with (15) in both models.

When $\xi$ is small this gives $|\mathbb E W|\lesssim\sqrt{\xi}$: truncate to $[-\xi^{-1/2},\xi^{-1/2}]$, use Kolmogorov distance on the bounded monotone truncation, and bound the remainder by the second moment. Likewise $\mathbb E W^2\ge1-C\sqrt{\xi}$ by using $\min(W^2,\xi^{-1/2})$, whose total variation as a function of $W$ is $2\xi^{-1/2}$, and bounding the normal tail by the fourth moment of $Z$. The iid variance of $W$ thus differs from one by $O(\sqrt\xi)$. Restandardizing changes the comparison to the normal by $O(\sqrt\xi)$ since the distribution function of the normal is uniformly Lipschitz in translation and in scale near one. Finally $w+1/n\lesssim n^{-1/(2d)}\lesssim\Lambda^{1/d}$, as $\eta\le1$. This proves (1), enlarging the constant for $\xi$ bounded away from zero.

## 6. The radial corollary and joint conclusion

By V §6, $A_u(x)\lesssim\|G\|_\infty$ on the shell and vanishes outside it. Indeed the wider tube function $G_2$ there is dominated by a constant times a local spherical average of $G_{1/2}\le G$. Also $s\asymp\delta^{(1-d)/2}\|G\|_2$. Inserting these bounds in $\Lambda$ proves (3). For any nonzero positive combination of intrinsic volumes $G$ is a positive constant by rotational invariance of the Kubota measures. The asserted rate follows, using $\delta^2\lesssim1/\log n$ from V.

For the joint assertion write $X_n$ for the vector centered and scaled coordinatewise and $\Sigma_n$ for its correlation matrix. These vectors are tight. Along any subsequence take a further subsequence with $\Sigma_n\to\Sigma$ and $X_n$ converging weakly to $X$. Every nonnegative linear combination $b\cdot X$ has law $N(0,b^\top\Sigma b)$ by the preceding result with the corresponding deterministic weights before standardization. If the limiting variance is zero, use convergence in second moment to zero for that combination of $X_n$. In particular $X$ has standard normal marginals, so all its joint moments are finite. For each integer $q\ge1$, $\mathbb E(b\cdot X)^q$ is a polynomial in $b$ agreeing on the positive orthant with that of $N(0,\Sigma)$. It agrees everywhere. Every real linear combination therefore has the corresponding normal law by moment determinacy. This proves $X\sim N(0,\Sigma)$, including for singular $\Sigma$. Continuity of the Gaussian law in its covariance and the subsequence argument give the claimed bounded-Lipschitz conclusion.
