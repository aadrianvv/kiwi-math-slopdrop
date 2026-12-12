> **ID:** `Wave 32.7` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2020
> **Target / Source:** [Random Structures & Algorithms, DOI 10.1002/rsa.21000, Q5.2](https://doi.org/10.1002/rsa.21000)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Scope & Prior-Work Credit:** Lasoń (2020) proves n/4 + o(n); retained scope is the exact additive constant in the all-tree setting.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-32-7.md)

---

# A uniform additive constant in online component stopping on trees

**Published question answered in full.** Lasoń's [Question 5.2](https://arxiv.org/abs/2001.07870) (2020 preprint, 2021 journal) asks whether the full-information optimal expected number of components on a fixed n-vertex tree is at most n/4+N for an absolute integer N. Yes; N=43 suffices. No sharp constant or characterization of optimal strategies (the separate Question 5.1) is claimed.

**Theorem.** For every n-vertex tree and every stopping rule in its uniformly random vertex exposure order, the expected number of components at stopping is at most n/4+43. This even holds if exact independent uniform arrival times are revealed as vertices arrive and stops between arrivals are permitted.

*Precise setting (verification campaign, 2026-12).* Let $`G`$ be a fixed tree on $`n`$ vertices whose vertices become active one at a time in a uniformly random order. In Lasoń's full-information (FI) variant a stopping algorithm $`A`$ may, after each activation, decide to stop using the set of currently active vertices (which it knows exactly); $`CC_G(A)`$ is the expected number of connected components of the subgraph induced by the active vertices at the stopping moment. Lasoń's Question 5.2 (arXiv:2001.07870v2, §5; RSA 59 (2021) 267–287) asks: *does there exist an integer $`N`$ such that for every tree $`G`$ on $`n`$ vertices, $`\max_A CC_G(A)\le n/4+N`$?* The theorem answers yes with $`N=43`$: for every $`n`$, every tree $`G`$ on $`n`$ vertices and every FI stopping algorithm $`A`$, $`CC_G(A)\le n/4+43`$. (Every FI algorithm is a stopping time of the continuous-time model below, which stops at an arrival time, so the continuous-time bound implies it.) Since the blind strategy "stop after $`\lfloor (n+1)/2\rfloor`$ vertices" already gives more than $`n/4`$ (Lasoń, Theorem 3.1), the bound is sharp up to the additive constant.

## Arrival-time drift

Assign independent uniform [0,1] times U_v. Their order is uniformly random. Let X_v(t)=1{U_v≤t}, root the tree at r, and denote the parent of v≠r by p(v). The component count is
    C(t) = X_r(t) + ∑_(v≠r) X_v(t)(1−X_{p(v)}(t)).
Indeed each component has a unique exposed vertex nearest to the root. Conditional on the entire history before t, each unseen vertex has arrival intensity 1/(1−t). Thus the predictable drift of C, with the indicators read just before time t, is
    D(t) = [1−X_r(t) + ∑_(v≠r) (1−X_{p(v)}(t))(1−2X_v(t))] / (1−t).
This also follows by compensating each of the finitely many arrival jumps; the compensator is absolutely integrable in expectation, since each displayed summand in absolute value is at most its unseen-parent indicator, and the root's term is at most its unseen indicator. Consequently for any admissible stopping time τ,
    E[C(τ)] = E[∫_0^τ D(t) dt].
Comparing with time 1/2, the excess is at most
    ∫_0^(1/2) E[(-D(t))_+] dt + ∫_(1/2)^1 E[D(t)_+] dt.
Here the stopping indicators may be correlated with the drift; the inequality follows pointwise by replacing each signed omitted/included increment with its possible positive part. The midpoint mean is n/4+1/4, because each vertex is exposed with probability 1/2 and each edge with probability 1/4.

Bipartition the tree. Treat separately the terms with parents in each of the two colors using (x+y)_+≤x_++y_+. For one color, condition on all arrival times of vertices of that parental color. Let Q(t) be the number of children of its unseen parents, with each child counted once. Independently of the conditioned times, the children lie in the other color and have IID uniform arrival times. Thus at fixed t the sum belonging to this color is distributed as S=Q−2 Bin(Q,t), conditional on Q=Q(t). The root term is nonnegative, so contributes nothing to the first integral and at most 1/2 to the second (its unconditional expected drift is 1).

## Uniform bound for each color

Write δ=|t−1/2| and q=Q(t). Before 1/2 bound E[(-S)_+|q], and after 1/2 bound E[S_+|q]. On the relevant event the magnitude is bounded by the magnitude of the centered binomial sign sum, of variance at most q; the event has probability at most exp(−2qδ²) by Hoeffding. Cauchy–Schwarz bounds the undesired expectation in either regime by sqrt(q) exp(−δ²q). This is zero if q=0.

For t≤1/2, put δ=1/2−t. Then q is a nondecreasing step function of δ, and u=δ sqrt(q) rises between jumps at derivative sqrt(q), and can only jump upwards. For Φ(u)=∫_0^u exp(−s²) ds, the integral of sqrt(q) exp(−δ²q) in this range is bounded pathwise by Φ(∞)<1. The factor 1/(1−t)≤2, so the first contribution is <2.

For 1/2≤t≤3/4, put u=(t−1/2) sqrt(Q(t)). The same integrand is the derivative of Φ(u) between jumps; its integral is at most Φ(∞) plus the sum of downward jumps in Φ(u). Suppose a parent of weight w (number of children) arrives when q>0 children still have unseen parents. Put x=w/q. The lost Φ value is
    Φ(u)−Φ(u sqrt(1−x)) ≤ 2x.
For x≥1/2 this follows from Φ(∞)<1. For x≤1/2 the interval has length at most ux and its integrand is at most exp(−u²/2), so the loss is at most x because u exp(−u²/2)≤1. Conditional on parental arrivals so far, each unseen parent has intensity 1/(1−t). Summing w/q over unseen parents gives 1 whenever q>0, so the expected sum of downward jumps is at most 2∫_(1/2)^(3/4) dt/(1−t)=2 log 2. Multiplying by the external drift factor (at most 4), this interval contributes <4(1+2 log 2)<10.

For t≥3/4, let a=2 sqrt(t(1−t))≤a0=sqrt(3)/2. For q≥2, the binomial exponential bound P(Bin(q,t)≤q/2)≤a^q gives E[S_+|q]≤qa^q. The inequality qa0^(q−2)≤∑_(j=0)^(q−1) a0^(j−1)≤1/[a0(1−a0)]<9 holds for q≥2. Thus qa^q≤9a²≤36(1−t). For q=1 the exact expectation is 1−t, and for q=0 it is zero. After multiplying by 1/(1−t), this interval contributes at most 9.

Each parental color therefore contributes less than 21; adding both colors, the root and the midpoint mean proves E[C(τ)]≤n/4+43.

## Prior work and what is new

*(Verification campaign, 2026-12.)* Lasoń, *Optimal stopping for many connected components in a graph*, Random Structures Algorithms 59 (2021) 267–287 (arXiv:2001.07870), proves for trees that the optimal blind algorithm achieves between $`n/4`$ and $`n/4+1`$ (Theorem 3.1) and that the FI optimum is $`(1/4+o(1))n`$ (Theorem 3.2, via Janson's inequality and a splitting of high-degree vertices); Question 5.2 asks for the uniform additive constant. Benevides–Sulkowska, *Maximizing the expected number of components in an online search of a graph*, Discrete Math. 345 (2022) 112668 (arXiv:2004.00938), extend the $`(1+o(1))`$-asymptotics to graphs of maximum degree $`o(\sqrt N)`$ and to lattices; they give no additive-constant bound and no result for unbounded degree beyond Lasoń's. The ingredients used here are standard: embedding the uniform order into i.i.d. uniform arrival times, the compensator (Doob–Meyer) identity for a counting process with intensity $`1/(1-t)`$ per unseen vertex, Hoeffding's inequality, and the Chernoff bound $`P(\mathrm{Bin}(q,t)\le q/2)\le(4t(1-t))^{q/2}`$. What this writeup adds is the uniform bound $`n/4+43`$ for all trees, which answers Question 5.2; the new ingredient is the pathwise control of $`\int\sqrt{Q}\,e^{-\delta^2Q}`$ through $`\Phi(\delta\sqrt Q)`$, charging each downward jump only its fractional reduction $`w/q`$, so that no degree bound is needed. A search of the works citing the source (Semantic Scholar, December 2026: three citing works) and of arXiv found no earlier answer.

## Reproducibility

No computation is used or bundled; the proof is purely analytic.

## Novelty and scope

The published source gives n/4+o(n) for unrestricted trees, and poses the uniform additive constant as Question 5.2. Benevides–Sulkowska [2022](https://doi.org/10.1016/j.disc.2021.112668) concerns asymptotic concentration under a maximum-degree condition and lattice variants, not a uniform finite additive gap for trees. Exact question wording, citation, papers, agent-repository and GitHub searches found no prior answer to the same target. Project duplicate search returned zero. Sharp N and exact optimal policies remain outside this proof. The mechanism controlling arbitrary large degrees is not a degree bound: the amount of variance that remains after the midpoint can drop in jumps, and the sum of their conditional rates is bounded because each jump is charged only its fractional reduction w/q.
