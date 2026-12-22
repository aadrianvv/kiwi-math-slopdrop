# Strong attraction from V_b for infinite rank-based Brownian systems: ALREADY SETTLED by a preprint of 22 December 2026

AI-generated research draft, not peer reviewed. Written 22 December 2026.

## Question
S. Banerjee, A. Budhiraja, *Extremal invariant distributions of infinite Brownian particle systems with rank dependent drifts*,
[arXiv:2207.08331v2](https://arxiv.org/pdf/2207.08331v2), Remark 3.9 (printed p. 10). Quoted:

> Given b >= -2 inf_n gbar_n, identify the set V_b in V such that for z in V_b, for each k in N,
> E^g_z(L*_k(t))/(kt) - (2/k)(g_0+...+g_{k-1}) -> b as t -> infinity. In this case, we conjecture that any
> gamma in P(R_+^infty) supported on V_b is in the strong domain of attraction of pi_b^g.

Here g is in D = l^2, gbar_n = (g_0+...+g_{n-1})/n, pi_b^g = product over n >= 1 of Exp(n(2 gbar_n + b)). "Strong domain of attraction"
(p. 9) means E_gamma psi(Z(t)) -> int psi d pi_b^g for every bounded continuous psi. pi_b^g is a probability law exactly for
b > -2 inf gbar_n, and also for b = -2 inf gbar_n = 0 when g is in D_1.

## Verdict: settled elsewhere. No novelty is claimed here.
Zhiyuan Liu, *Invariant gap laws and exact domains of attraction for infinite rank-based Brownian systems*, Zenodo, version v1,
record created 2026-12-22, [doi:10.5281/zenodo.25512368](https://doi.org/10.5281/zenodo.25512368) (unrefereed; the author discloses
AI assistance). Its Theorem 2 states, for every g in l^2, every admissible a >= 0 and every deterministic admissible start x, that
these are equivalent (among others): log N_x(r)/r -> a; the gap law at time t converges weakly to pi_a^g; E_x L_1(t)/t -> 2g_1 + a
(ranks there start at 1). This gives V_b exactly, and the conjecture for point masses. Dominated convergence over the start gives
it for every gamma supported on V_b. Theorem 1 there also classifies all invariant gap laws, and Theorem 3 treats random starts.

What was checked of the preprint: the statements of Theorems 1-3 against the source question, Section 6 (count exponent, speeds and
rates), and a reading, without verifying every estimate, of parts of Sections 2, 3 and 9. **Its proof was not refereed here.** Sections 4, 5,
7, 8, 10 and the appendices were not read.

The earlier note `probability/banerjee-budhiraja-atlas-deterministic-rate-basin.md` (exact V_b; attraction for g = 0) is therefore
subsumed as well. Zero drift is used only in its Section 4, where the named particles are independent, so that the
centred cloud has a Poisson limit. Its Sections 1-3 allow signed drifts.

## An independent argument, for whoever referees the preprint
The outline below was found before the preprint turned up in the search. It avoids the free-particle estimates and Poisson limits,
so it is a useful cross-check. **It is an outline: not written out in full, not refereed, not tested numerically.** Work was
stopped here because the question is settled.

Notation: ranks from 0, S_k = g_0+...+g_{k-1}, dY_i = g_i dt + dB_i + (dL_i - dL_{i+1})/2, Z_i = Y_i - Y_{i-1}, started at 0 = x_0 <= x_1 <= ...
"Synchronous" means that systems share the rank noises B_i. An infinite system is the a.s. limit of its first M particles as M grows
(source, Remark 2.3).

**A. Single crossings persist.** Let V, V' be synchronous g-systems and c real. If V_i - V'_i - c is <= 0 for i < k and >= 0 for
i >= k at time 0, then at each later time it has the same form for some k(t). *Proof idea.* Take M particles and replace reflection by the
force lambda (Z_i)^-. The difference D then solves D' = A(t) D with A tridiagonal, off-diagonal entries in [0, lambda], zero row sums.
For small h, I + hA is nonnegative with nonnegative 2x2 minors, so all products preserve one sign change. Let lambda -> infinity (normal
reflection in a convex cone; the penalty scheme converges pathwise), then M -> infinity. The same linear system gives order
preservation, sup-norm contraction, and that deleting particles on the right increases positions and gaps.

**B. A far perturbation is negligible.** Let V <= V^up be synchronous, with V_k(t)/t -> -beta/2 in probability for every k. Given eta > 0
choose K with |g_i| <= eta for i >= K. Put l(r) = -beta t/2 + eps t + (theta/2 + eta)(t - r) with theta >= beta, F(0) = 0 and
F'(u) = min(1, e^{-theta u}). Until V^up_K first exceeds l, the process
Phi(r) = sum_i [F(V^up_i - l) - F(V_i - l)] is a nonnegative supermartingale:
- the local-time terms cancel, because F is the same for every rank and all differences keep their sign;
- for ranks i <= K both arguments are <= 0, where F is linear, so these terms have no drift, *whatever g_i is*;
- for i > K, (theta/2 + eta + g_i) F' + F''/2 is nonincreasing in u.

If V^up_K reached l, then V^up_K - V_K >= eps t/2 with high probability, so Phi >= eps t/2. Hence if V^up_i(0) = V_i(0) for i <= K
and Phi(0) -> 0, then V^up_k(t) - V_k(t) -> 0 in probability for every fixed k.

**C. Speeds.** From pi_a, E L_k(1) = 2S_k + ka (Tanaka's formula, exponential densities at 0, no triple collisions via Girsanov, which uses
sum g_i^2 < infinity). So E[Y_0(1) - Y_0(0)] = -a/2. Birkhoff's theorem and the pathwise bound Y_0(s) <= Q_m(s) + 2 eta s (Q = ranks of the free
named particles, m fixed) give Y_0(t)/t -> -a/2. If log N(R)/R -> b, monotonicity in the starting positions, compared with
stationary copies a > b and 2d < a < b (d = -inf gbar_n), gives Y_k(t)/t -> -b/2 for each k.

**D. Ordering the gaps.** Let V, V' be synchronous with count exponents beta < alpha (beta = 0 allowed) and speeds -beta/2, -alpha/2.
One starts from z and the other is stationary. At time t the relevant levels are c = ((alpha - beta)/2 +- eps) t. At time 0,
V_j - V'_j is about (1/beta - 1/alpha) log j and crosses these levels only near log j = alpha beta t/2, where V_j is about alpha t/2.
Let J be the last index such that V_i - V'_i <= c_min for all i <= J, and set V^up_j = max(V_j, V'_j + c_max) for j > J.
This changes finitely many ranks and makes the crossing single for *every* relevant c. With theta = (alpha + beta)/2,
Phi(0) <= exp{(alpha beta/2 - (alpha+beta)^2/8 + O(eps)) t} = exp{(-(alpha-beta)^2/8 + O(eps)) t}, so B applies.
By A, V^up(t) - V'(t) is nondecreasing over the low ranks. Hence P(Z^V_k(t) >= Z^{V'}_k(t) - delta) -> 1 for all fixed k and delta > 0.

**E. Conclusion.** Let z have count exponent b. For a > b, Z(t) is asymptotically above a variable of law pi_a^g. For 2d < a < b it is
asymptotically below one. Letting a -> b, continuity of the rates gives Z(t) => pi_b^g when b > 0. When b = 0 and g is in D_1, the upper bound
comes instead from keeping only the lowest N_j particles. That gap process is larger, and it converges to the
product of Exp(2k(gbar_k - gbar_{N_j})) for k < N_j, which tends to pi_0^g as j -> infinity.

**F. V_b implies exponent b.** If N(R_n) >= e^{aR_n} with a > b, the bound in C at time 2R_n/a makes the front too low. If instead
limsup log N(R)/R <= b but N(R_n) <= e^{(b - delta)R_n}, take T = R_n/(b/2 + eps') and max(b - delta, 2d) < a < b. Raise the particles beyond R_n
above a stationary a-system shifted by -kappa' T, with kappa' just above (b-a)(b-delta)/(2a). By B this is negligible at time T, and
the front is then at least -(a/2 + kappa')T, strictly above -bT/2, which contradicts E L_1(t)/t -> 2g_0 + b.

Steps to attack first if this is ever written up: (i) in B, passing the stopped supermartingale from M particles to the limit, and the high-probability
bound on sup_{r<=t} (V_K(r) + beta r/2); (ii) in A, convergence of the penalty scheme for the unbounded cone;
(iii) uniformity of the o(t) errors in D over ranks up to e^{Ct}; (iv) uniform integrability in F.

## Literature search (22 December 2026)
- arXiv API: "infinite Atlas", "Atlas model" + gap, Banerjee + Budhiraja, "rank-based diffusions", "competing Brownian particles". No
  solution there. Recent related papers seen (abstracts only): 2501.07840, 2601.02501, 2605.17677, 2607.05671.
- Web searches on the problem's name with 2025/2026: nothing.
- Zenodo: "infinite Atlas" returns exactly the record above.
- hexagonmath.org: "infinite Atlas model" and "rank-based Brownian" return 0 works; "Atlas" alone returns 24, of which only the
  first was looked at (unrelated).
