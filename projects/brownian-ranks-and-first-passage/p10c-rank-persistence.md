# Two families of persistence exponents

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/r016.md)

In [Ben-Naim and Krapivsky (2010), §§III–VII](https://arxiv.org/abs/1009.0239) there are two rank problems. We use $N$ independent standard Brownian motions on the line. In the **origin** problem at least $n$ positions must remain positive at every time. In the **leadership** problem a designated particle must remain among the rightmost $n$ at every time. Start at any fixed interior point of the allowed cone. Write $\beta_n(N),\gamma_n(N)$ for the respective survival exponents, meaning a probability $t^{-\lambda+o(1)}$ to survive to time $t$ at fixed $N$. The exponents transfer to the paper's nearest-neighbor model by §4.

Let $\Lambda(a)$ be the decay rate of a variance-one stationary Ornstein–Uhlenbeck process with covariance $e^{-|s|/2}$ killed at $a$ on the half-line $(a,\infty)$. Equivalently $\Lambda(a)$ is the least positive root in $\lambda$ of $D_{2\lambda}(a)=0$, where $D$ is the parabolic cylinder function. Indeed the Dirichlet eigenfunction equation is $f''-xf'+2\lambda f=0$, with Gaussian-square-integrable solution proportional to $e^{x^2/4}D_{2\lambda}(x)$.

**Proposed results.**

* If $n/N\to x\in(0,1)$, then $\gamma_n(N)\to\Lambda(\Phi^{-1}(1-x))$, where $\Phi$ is the standard normal distribution function. This proves the proposed exactness of the bulk leadership formula (28)–(30). In particular the median limit is $1/2$.
* If $(n-N/2)/\sqrt N\to z$ is finite, then $\beta_n(N)\to\Theta(2z)$, the persistence rate above $2z$ of the stationary centered Gaussian process of covariance
$$
             R(s)=\frac{2}{\pi}\arcsin(e^{-|s|/2}).
$$
  For every finite $a$, $\Theta(a)>\Lambda(a)$. Thus the scaling in (15) holds, and the cone approximation in (16) strictly underestimates the limit everywhere. In particular the median limit exists and exceeds $1/2$. We do not certify the paper's numerical estimate $1.16$.

*Source conventions.* In the source, $S_n(t)$ is the probability that the $n$th rightmost particle stays positive, which is the event that at least $n$ positions stay positive, from starts in the positive half-line (§II); $P_n(t)$ is the probability that the initial leader's rank never falls below $n$ (§VI). Eq. (15) uses $z=(n-N/2)/\sqrt N$, and the circular-cone prediction (16), $D_{2\beta}(2z)=0$, is $\beta=\Lambda(2z)$ in the notation above. In (29)–(30), $\sqrt2\,\mathrm{erfc}^{-1}(2x)=\Phi^{-1}(1-x)$, so (30) is $\gamma=\Lambda(\Phi^{-1}(1-x))$. The source poses no formal conjecture: for (30) it reports that simulations "strongly suggest" asymptotic exactness and calls a proof a challenge (§§VI–VII); for the origin problem it reports the simulated median $1.16$ against the cone value $1/2$ (after (19)) and calls an asymptotically exact framework "the other major challenge" (§VII).

The [limiting survival curves](supporting/ranks/crossover.md) give joint time and population limits from deterministic starts, on time scales $N$ for origin crossings and $\ell_N^2$ for leadership. This is a time-rescaled form of the source’s equation (18); at fixed physical time both survival probabilities tend to one. The [rare-event analysis](p10d-orthant-hitting.md) and [majority analysis](p10f-majority.md) treat the two tails of the origin problem. See the [priority notes](supporting/ranks/PRIOR.md). The limit concerns exponents, with the time limit taken first. The finite-time limits used below start in Gaussian equilibrium in logarithmic time.

## 1. A dimension-free transfer

For leadership take $1\le n<N$, since at $n=N$ survival is certain. For either cone write $Q_N(T)$ for the probability of staying in it on $[0,T]$ for $N$ independent stationary Ornstein–Uhlenbeck processes with the above normalization. For its exponent $\lambda$ we have
$$
                e^{-(T+4)\lambda}\le Q_N(T)\le e^{-T\lambda}.       \tag{1}
$$
In the leadership problem the open cone means that at most $n-1$ rivals equal or exceed the tag. Taking the closure instead has no effect on the Brownian exponent. Both cones are connected Lipschitz epigraphs, using the all-ones direction for the origin cone and the tagged direction for leadership. The bounding order statistics are Lipschitz. Intersections of distinct boundary hyperplanes are polar, and a single tie is crossed immediately.

As in [the laggard proof, §2](p10a-laggard.md#2-a-stationary-hitting-problem), the killed semigroup is compact, self-adjoint and positivity improving. Its principal eigenvalue is $e^{-T\lambda}$ by the time change $e^{-s/2}(x+B(e^s-1))$ and the positive projection from every interior point. Let $f$ be its nonnegative unit eigenfunction extended by zero under standard Gaussian measure. By the spectral expansion
$$
 e^{-T\lambda}(\mathbf E f)^2\le Q_N(T)\le e^{-T\lambda}.
$$
Comparison with the free semigroup at small times gives $\mathbf E|\nabla f|^2\le2\lambda$ by Hermite expansion. Gross's Gaussian logarithmic Sobolev inequality gives $\mathbf E f^2\log f^2\le4\lambda$. Jensen applied to $1/f$ under $f^2$ times Gaussian measure gives $(\mathbf E f)^2\ge e^{-4\lambda}$, proving (1).

Consequently, if $Q_N(T)\to Q(T)>0$ at every fixed $T>0$, then
$$
 \frac{-\log Q(T)}{T+4}\le\liminf_N\lambda\le\limsup_N\lambda
                          \le\frac{-\log Q(T)}T.                   \tag{2}
$$
The limsup is finite by taking $T=1$, and letting $T$ increase proves existence of both the limiting exponent and the persistence rate $\lim_{T\to\infty} -T^{-1}\log Q(T)$, with the same value.

## 2. Finite intervals

In leadership, at every fixed time the $n$th largest rival converges in probability to $a=\Phi^{-1}(1-x)$. This convergence is uniform on each compact interval in probability. For fixed $\epsilon>0$ partition it into finitely many short intervals. The probability a single path exceeds $a+\epsilon$ anywhere in one interval is strictly less than $x$ for sufficiently short intervals by continuity. The probability of staying above $a-\epsilon$ throughout is strictly greater than $x$. Apply the law of large numbers to those two counts on each interval. Thus survival converges to the probability the independent tag stays above $a$, which gives the first result by (2).

For the origin problem put $g(v)=2\mathbf1_{\{v>0\}}-1$. The sum of $g(X_i(s))$ divided by $\sqrt N$ converges on each $[0,T]$ in the uniform empirical-process sense to the continuous Gaussian process with covariance $R$. The covariance follows from the bivariate normal quadrant formula. For tightness, bracket all functions on a small time interval by the infimum and supremum there. A path hits zero on an interval of length $\delta$ with probability $O(\sqrt\delta)$ by the Brownian time change, reflection and bounded initial density. Thus the brackets have $L^2$ width $O(\delta^{1/4})$, and the bracketing entropy integral is finite. Apply the standard bracketing central limit theorem (van der Vaart and Wellner, Theorem 2.5.6). Equivalently one can index by a countable dense set with the endpoints included. A finite sample almost surely has no simultaneous zeros and no zero local extremum, so the infimum of the count is unchanged. The limiting process has continuous paths by Gaussian moment bounds.

For either limiting Gaussian process the minimum on $[0,T]$ has no atoms and has positive probability of exceeding any finite level. Regress on its initial standard normal value. Conditional on the continuous residual the coefficient of that value is continuous and bounded below by a positive constant, so the minimum is strictly increasing with range the whole line. Applying (2) to the origin threshold $(2n-N)/\sqrt N$ proves the second convergence.

## 3. Strict separation from the circular-cone prediction

In fact $\Theta(a)>\Lambda(a)/\log 2$, so the median limit exceeds $1/(2\log 2)$. Expand
$$
 R(s)=\sum_{j\ge1} c_j e^{-j|s|/2}
$$
by the arcsine series, with nonnegative coefficients summing to one. Move all mass at $j>M$ to $M$, giving coefficients $c'_j$ and increasing the covariance. The new process is $v\cdot X$ for $v_j=\sqrt{c'_j}$ and independent Ornstein–Uhlenbeck coordinates of speeds $j$. By Slepian's inequality on finite time grids and continuity, $\Theta(a)$ is at least the principal decay rate of this diffusion killed outside $v\cdot x>a$.

The unit ground state $f$ extended by zero has energy
$$
 \frac12\sum_{j=1}^M j\,\mathbf E|\partial_j f|^2
  \ge \frac{\mathbf E|\partial_v f|^2}{2\sum_{j=1}^M c'_j/j}
  \ge \frac{\Lambda(a)}{\sum_{j=1}^M c'_j/j}.
$$
Use Cauchy–Schwarz, then the one-dimensional Dirichlet inequality on each normal line after rotation. The energy comparison follows also from the free Hermite expansion as in §1. Sending $M\to\infty$ gives the result since $\sum c_j/j=\tfrac12\int_0^\infty R(s)\,ds=\log 2$ as evaluated in [the majority proof](p10f-majority.md). The estimate $\Theta(a)\ge\Lambda(a)/\log 2$ is itself strict at finite $a$. Indeed keep the first coordinate and combine the remaining ones along their normalized normal direction. By weighted Cauchy–Schwarz in those coordinates followed by slicing in the remaining orthogonal directions, the energy is bounded below by the two-coordinate Dirichlet rate with speeds $1$ and $(1-c_1)/\sum_{j\ge2} c'_j/j$ and normal $(\sqrt{c_1},\sqrt{1-c_1})$. Send $M\to\infty$ using uniform multiplicative comparison of the two forms. The second speed tends to $v=(1-c_1)/(\log 2-c_1)>1$. Equality in the final two-coordinate Cauchy–Schwarz bound would force the extended ground state gradient parallel to $(\sqrt{c_1},\sqrt{1-c_1}/v)$ almost everywhere. The ground state would be constant along lines perpendicular to that vector and hence vanish, since almost every such line meets the exterior half-space. This contradicts normalization. The two-dimensional minimizer exists by compactness.

In particular the bound is strict relative to $\Lambda(a)>0$ for every finite $a$.

## 4. Transfer of the powers to lattice walks

For clarity one can transfer just the logarithmic exponent without any boundary smoothness assumptions beyond the epigraph property above. Run independent rate-one continuous-time symmetric nearest-neighbor walks in each coordinate. Their discrete jump chain chooses one coordinate uniformly at each step. For fixed $N$ Poisson concentration and monotonicity transfer any polynomial survival exponent between these clocks by comparing times differing by constant factors.

Use the classical Komlós–Major–Tusnády coupling on each coordinate's iid unit-time increments (mean zero, variance one, finite exponential moments). For any fixed $A$ the path up to $t$ is within $C_A\log t$ of Brownian motion in sup norm except with probability $O(t^{-A})$. The extension from integer times follows from the union bound on the unit-interval Poisson jump counts and Brownian oscillations. Translating the Brownian start forward by a large multiple of $\log t$ in the epigraph direction therefore bounds the walk survival from above, also for weak boundary conventions. By monotonicity this start is dominated for survival by $C\log t$ times a fixed interior direction. Brownian scaling gives the desired upper bound $t^{-\lambda+o(1)}$ with $A>\lambda+1$.

For a lower bound, first get the walk to distance of order $\log t$ in the interior at cost at most a power of $\log t$ in reciprocal probability. Let $v$ be the epigraph direction and fix a small ball about $v$ with closure in the cone. Reach a point in the ball scaled by a sufficiently large fixed $R$ by finitely many favorable coordinate jumps. For origin one can increase all coordinates and for leadership increase the tag. From the ball at scale $R$ reach the ball at scale $2R$ in time $R^2$ while remaining in the cone, with probability bounded below by a positive constant uniformly for large $R$. This follows by the functional central limit theorem and positive probability of staying in a narrow tube around the straight path to $2v$ in rescaled coordinates, uniformly over starting points by compactness. Iterate for $O(\log\log t)$ stages to scale $C\log t$, costing $O((\log t)^2)$ time. By choice of $C$ and the small ball, the coupling for the remaining time now permits comparison from below with Brownian survival from $v$. Indeed subtracting $v$ and any possible coupling error from the new starting point leaves a vector whose addition takes the cone into itself, by the Lipschitz epigraph inequality. This proves the matching exponent. It applies also with any tie convention intermediate between strict and weak survival from an interior start.

## Prior work and what is new

* **Source and its own bounds.** [Ben-Naim and Krapivsky (2010)](https://arxiv.org/abs/1009.0239), J. Phys. A 43, 495008, give the scaling forms (15) and (28), the cone formulas (16) and (30), the simulated median $1.16$ after (19), and in §VII the remark that by the Rayleigh–Faber–Krahn inequality the circular-cone values are rigorous lower bounds for every finite $N$. Granting that the finite-$N$ cone values converge to (16), as derived there, this already gives the non-strict inequality $\Theta(a)\ge\Lambda(a)$ once the limit of §2 exists. Their survey [Ben-Naim and Krapivsky, arXiv:1306.2990](https://arxiv.org/abs/1306.2990), §6 after Eq. (42), states on numerical evidence that the leadership scaling function "is exact", and in §8 lists the origin problem as a case where the cone approximation "fails to predict the actual scaling function".
* **Ingredients that are not new.** The one-dimensional rate $\Lambda(a)$ is the classical exponent of Brownian motion staying on one side of a square-root boundary $c\sqrt{1+t}$, equivalently of the Ornstein–Uhlenbeck process below a constant level, given by a zero of a parabolic cylinder (Kummer) function; see Breiman, *First exit times from a square root boundary*, Proc. Fifth Berkeley Symp. Math. Statist. Probab., Vol. II, Part 2 (1967), 9–16, [MR 212865](https://mathscinet.ams.org/mathscinet-getitem?mr=212865), as cited in [arXiv:2506.15949, §1](https://arxiv.org/abs/2506.15949). The arcsine covariance $R$ is Sheppard's quadrant formula; for equal starts the finite-horizon Gaussian limit of the median and of the sign sum also follows from [Swanson, Theorem 2.1](https://arxiv.org/pdf/math/0507524#page=3) and [Kuelbs and Zinn, Theorem 2](https://arxiv.org/pdf/1308.4194#page=7) (see the [priority notes](supporting/ranks/PRIOR.md)). Standard tools: [Gross (1975)](https://doi.org/10.2307/2373688) logarithmic Sobolev inequality, [van der Vaart and Wellner (1996), Theorem 2.5.6](https://doi.org/10.1007/978-1-4757-2545-2), [Slepian (1962)](https://doi.org/10.1002/j.1538-7305.1962.tb02419.x) and the [Komlós–Major–Tusnády coupling (1976)](https://doi.org/10.1007/BF00532688).
* **What this writeup adds.** Proofs that both large-$N$ limits of the exponents exist, with the leadership limit equal to the source's formula (30) and the origin limit identified as the persistence rate $\Theta(2z)$ of the arcsine-covariance Gaussian process; the dimension-free transfer (1)–(2) between exponents and finite-time stationary survival; the quantitative bound $\Theta(a)>\Lambda(a)/\log 2$, hence a strict gap below the cone prediction (16) at every level and a median limit above $1/(2\log 2)\approx0.721$; and the transfer of the exponents to the lattice model. The campaign review found no earlier proof of these statements. The numerical value of $\Theta$, in particular the source's $1.16$, is not determined.

**Reproducibility.** The proof uses no computation and none is bundled.
