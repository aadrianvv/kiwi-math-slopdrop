# Joint threshold and downcrossing counts in the zero-entrance Wright–Fisher process

Research draft, 18 December 2026. Proposed proof for independent review, not externally refereed.

This is the downcrossing companion to [the threshold-count law](aldous-shkolnikov-wright-fisher-threshold-count-law.md). It treats the other part of [Aldous–Shkolnikov, EJP 18 (2013), paper 47, Problem 6.1, p. 16](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=16), and gives the two requested counts jointly. For \(0<a<b<1\), \(N_b\) counts distinct alleles ever reaching \(b\); \(D_{ab}\) is the sum of their completed downcrossings from \(b\) to \(a\), with the inactive/active alternating convention of their §5.1. This is a convergent distribution formula evaluated by finite-dimensional expectations and polynomial Markov transition matrices, not a claim of an elementary named law. It is for the canonical neutral 0-Wright–Fisher entrance only; it does not address their unrelated extremal variance Conjecture 5.2 for arbitrary martingale systems. A targeted search found no exact prior distribution formula in this setting. Counting a threshold as reached or strictly exceeded gives the same answer almost surely, by immediate crossing at every finite hit of the interior level.

## 1. Bounded-payoff coefficients

Write \(\mathbb D_c=\{w\in\mathbb C:|w|\le1\}\). Let \(u,z\in\mathbb D_c\), with \(0^0=1\). In an ordinary finite neutral Wright–Fisher process, track \(m\) labels at initial active frequencies \(x\in\Delta_m=\{x_i\ge0,\sum_i x_i\le1\}\) and aggregate the others. For tracked label \(i\), put
\[
 B_i=\mathbf1\{\sup_{t\ge0}X_i(t)\ge b\},\qquad
 C_i=\text{number of completed }[a,b]\text{ downcrossings of }X_i .
\]
A coordinate initially at or above \(b\) starts active; all others start inactive. Once an inactive coordinate hits \(b\), it becomes active; when an active coordinate hits \(a\), it records a completed downcrossing and becomes inactive. Define the finite neutral reward
\[
 F_m(x;u,z)=E_x\prod_{i=1}^m(1-u^{B_i}z^{C_i}).
 \tag{1}
\]
For \(H_m(x)=\prod_i x_i\), put \(Q_m(x;u,z)=b^m F_m(x;u,z)/H_m(x)\) when \(H_m>0\). The reward is zero unless all labels reach \(b\), and each factor has modulus at most 2. The product joint-hit bound of the companion therefore gives
\[
 |F_m(x;u,z)|\le 2^m b^{-m}H_m(x),\qquad |Q_m(x;u,z)|\le 2^m .
 \tag{2}
\]
These bounds include states where some \(x_i\ge b\) by removing already-hit labels in the joint-hit bound. For \(u,z\in[0,1]\) the corresponding bound is 1 instead of \(2^m\) for the normalized reward.

Let \(Y\) be the \(m\)-active Wright–Fisher diffusion with mutation parameters \(2\) in every tracked coordinate and \(0\) in the aggregate, started with all tracked coordinates zero; its generator is (1) in the companion. Put \(\sigma_b=\inf\{t\ge0:\max_iY_i(t)\ge b\}\) and
\[
 q_0(u,z)=1,\qquad
 q_m(u,z)=E_0^{\mathcal A_m}\!\left[
          e^{-\binom m2\sigma_b}\,Q_m(Y(\sigma_b);u,z)\right],
 \quad m\ge1 .
 \tag{3}
\]
The true exit state has all coordinates strictly positive, as proved in the companion from the squared-Bessel representation, and the exit time is finite.

**Theorem.** The joint generating function is
\[
 \boxed{\quad
 G(u,z)=E_0[u^{N_b}z^{D_{ab}}]
       =\sum_{m=0}^{\infty}\frac{(-1)^m q_m(u,z)}{m!\,b^m},
       \qquad |u|,|z|\le1 .
 \quad}
 \tag{4}
\]
The error from truncating at \(m=M\) is at most \(\sum_{m>M}(2/b)^m/m!\), or \(\sum_{m>M}(1/b)^m/m!\) for real \(u,z\in[0,1]\). All individual joint probabilities follow by extracting the coefficient of \(u^n z^d\); for example use the two Fourier coefficient integrals on any two circles of radii in \((0,1)\). The absolute truncation error for those probabilities is then bounded by the same remainder times the two inverse radius powers. Setting \(u=1\) gives \(D_{ab}\) alone, and setting \(z=1\) yields \(q_m=(1-u)^m r_m(b)\) and the companion threshold law.

As a check on the phase convention, at \(m=1\) the tilted discount vanishes and the exit state is \(b\), so \(q_1=1-u\,E_b z^{C_1}\). In standard gambler's-ruin notation,
\[
 E_b z^{C_1}=1+(z-1)\frac{(1-b)/(1-a)}
                 {1-z\,a(1-b)/(b(1-a))}.
\]
Indeed the first downcrossing has chance \((1-b)/(1-a)\) and each further complete downcrossing multiplies that tail by \(a(1-b)/(b(1-a))\).

## 2. Transform only until the first activation

For positive \(x_i<b\), before the first \(b\) hit all \(B_i\) are still unregistered and every \(C_i=0\), with every label inactive. At the first hit \(\sigma_b\), restart the *neutral* process from the first-hit state. This registers all labels at \(b\) immediately and starts them active; all other labels remain inactive. The cumulative neutral reward is exactly (1) applied to that state. In particular, there is **no** product tilt asserted through a mixed active/inactive phase. If any label is already zero at the first hit, its factor in (1) is zero. The product change of measure (6) from the companion, stopped first on \(\{\sigma_b\le T\}\) and then with \(T\to\infty\), yields
\[
 \frac{b^mF_m(x;u,z)}{H_m(x)}
    =E_x^{\mathcal A_m}\!\left[e^{-\binom m2\sigma_b}
                                  Q_m(Y(\sigma_b);u,z)\right] .
 \tag{5}
\]
The bounded complex payoff in (2) justifies the limit. This argument includes simultaneous hits without choosing a preferred label.

We justify the initial-state continuity of (1), which is important for (5) at the entrance. Neutral Wright–Fisher paths converge in law on every finite time interval as the initial point varies, by the polynomial moment/martingale problem argument in the companion. For the limiting law choose a terminal time \(T\) at which no tracked coordinate equals \(a\) or \(b\) almost surely; such times have full Lebesgue measure because each level has nonzero variance rate and zero occupation time. At each first or subsequent hit of one of these levels, that coordinate has values strictly on the other side arbitrarily soon afterward, by its nondegenerate local quadratic variation. Under uniform path approximation this makes all successive alternating hit times below \(T\) continuous: induct from the previous hit, which is at the other level, bound potential earlier hits away on compact subintervals before the next hit, and use strict crossing for the reverse bound. There cannot be infinitely many completed crossings on a compact time interval by uniform continuity and the positive gap \(b-a\). Absence of a further hit by \(T\) is stable, since the limiting path on the remaining compact interval does not touch the next target. A coordinate starting exactly at \(b\) activates immediately in the limit, and any nearby coordinate starting below activates within a time tending to zero by the same immediate strict crossing; if starting above \(b\) the active convention already applies. Thus the finite-horizon reward is almost surely continuous under uniform path convergence. The error from discarding later times is uniformly bounded by a constant depending only on \(m\) times \(T^{-1}\), using the uniform neutral scalar absorption mean at most \(2\log2\) for each coordinate. This proves continuity of (1), hence of its normalized version wherever the active coordinates are positive.

Under the tilted law, first-hit time and first-hit state converge jointly as \(x\to0\), by the strict crossing and compact-time path argument of the companion. Their limit has positive active coordinates, even when some coordinates simultaneously equal \(b\). The continuity just proved and (2) therefore show that the left side of (5) converges to (3) as \(x\to0\) through positive active vectors. This is a joint limit with no relative-size restrictions. For \(m=1\) the statement also follows directly from one-dimensional gambler's ruin.

## 3. Sum over labels at the zero entrance

For an ordinary neutral process starting with masses \(\mathbf p=(p_i)_i\), expand the product over labels of \(u^{B_i}z^{C_i}=1-(1-u^{B_i}z^{C_i})\). The expectation of its term over a set of \(m\) labels is (1) for those \(m\) masses, by coordinate aggregation. Even with countably many labels, the expected sum of absolute products is bounded by
\[
 \sum_{m\ge0}(2/b)^m \sum_{i_1<\cdots<i_m}p_{i_1}\cdots p_{i_m}
 \le \sum_{m\ge0}\frac{(2/b)^m}{m!}.
\]
Here we used the pointwise bound by \(2^m\) times the indicator of all \(m\) hits and then the joint-hit estimate; this establishes legitimate absolute summation, not just a bound on the signed expected terms. Also only finitely many labels reach \(b\) almost surely since their expected count is at most \(1/b\), and each individual neutral path has finitely many downcrossings before its almost-sure finite absorption. Thus the product is the joint generating function.

Use the embedded ordinary neutral future at the positive splice times \(s\downarrow0\) in [Aldous–Shkolnikov §6 and Proposition 3.6](https://projecteuclid.org/journals/electronic-journal-of-probability/volume-18/issue-none/Fluctuations-of-martingales-and-winning-probabilities-of-game-contestants/10.1214/EJP.v18-2422.pdf#page=7), conditional just on its ranked initial masses. Almost surely \(\max_i p_i(s)\to0\). Moreover the ranked entrance is continuous at its zero configuration so no allele has reached \(b\) before all sufficiently small \(s\) on each path. Then restarting all labels inactive is exactly correct, with no lost previous marks or incomplete downcrossings. Since the sum of products over distinct unordered \(m\)-tuples tends to \(1/m!\) as the largest mass tends to zero, the joint entrance limit from (5) yields each term in (4), including its sign. The factorial dominant series permits passage through the label sum and through the random initial masses. This proves (4) for the full law.

## 4. Finite-dimensional evaluation

The same triangular polynomial generator matrices displayed in the companion evaluate the coefficients here: first a tilted run of the \(m\) active coordinates from zero, then a neutral run of the same \(m\) coordinates starting at its exit. Neither requires enumerating any untracked labels. On a finite time grid the neutral reward is obtained by keeping one active flag and one integer count per label, reading \(b,a,b,a,\ldots\) in that order; the payoff is a bounded function of the grid coordinates on a finite product of simplices. Polynomial cylinder expectations are calculated by successive finite matrix exponentials of the polynomial generators. Continuous cutoffs approximating the finite grid tests, and then polynomial approximation of those cutoffs, give the same expectation in the limit. One can use strictly crossed thresholds with smooth cutoffs and let the cutoffs decrease to zero, or choose positive grid times with no atom at either threshold. The strict-crossing argument in §2 gives the refining-grid limit, and the uniform neutral absorption bound permits the horizon to grow.

For the first tilted run the exit from the observation grid converges to the true exit by the same strict crossing of \(b\); truncate its horizon using the uniform mean-time bound from the companion. When evaluating its boundary reward, use a continuous quotient cutoff where \(\min_iY_i\le\delta\). The true exit has positive active coordinates, so dominated convergence and (2) remove this cutoff. With that cutoff fixed, evaluating the continuation at the sampled state just past the hit causes no problem, since the finite neutral reward is continuous there too including starting values above \(b\). On a fixed grid the possible switch times form a finite set, and the two polynomial transition schemes can be composed at the switch. This specifies a deterministic sequence of finite matrix operations for (3) and (4) with rigorous convergent time, grid and cutoff limits and the explicit outer series truncation bound; it does not just recast the original infinite-allele law as another infinite-allele process.