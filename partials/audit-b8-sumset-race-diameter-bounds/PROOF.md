> **ID:** `Audit B8` · **Category:** Partial Theorem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2026
> **Target / Source:** [Fox–Kravitz–Shengtong Zhang (Mar 2026), EJC 33 P1.56, Thm. 7 & §4](https://www.combinatorics.org/ojs/index.php/eljc/article/view/v33i1p56)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/density-race-superlinear-lower.md`](supporting/density-race-superlinear-lower.md), [`supporting/root-race-affine-segments.md`](supporting/root-race-affine-segments.md), [`supporting/density-race-log-free-audit.md`](supporting/density-race-log-free-audit.md), [`supporting/density-race-affine-entropy-addendum.md`](supporting/density-race-affine-entropy-addendum.md), [`supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md`](supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md)
> **Scope & Prior-Work Credit:** Source is Fox–Kravitz–Shengtong Zhang, EJC 33 P1.56 (Mar 27, 2026; arXiv:2506.05691), Theorem 7: H+1 ≤ ν(H) ≪ H³. Both new bounds improve that theorem; the O(H²) construction reuses their κ(H)-construction gadgets (gap carriers and additive-basis buffers) without the 10H offset, and the lower bound uses Kneser, Granville–Walker (arXiv:2006.01041) and the Liu–Mattos–Szabó count of sets with small sumset (arXiv:2407.04492, Thm 1.4). Exact exponent in [3/2, 2] remains open.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/audit-b8.md)

---

# A log-free universal lower bound for integer sumset-race diameter

**Statement.** For $`H\in\mathbb N`$ let $`\nu(H)`$ be the least $`N`$ such that for every sign vector $`(\epsilon_1,\dots,\epsilon_H)\in\{-,+\}^H`$ there are $`A,B\subseteq[0,N]\cap\mathbb Z`$ with $`\mathrm{sgn}(|hA|-|hB|)=\epsilon_h`$ for every $`1\le h\le H`$, where $`hA=\{a_1+\dots+a_h:a_i\in A\}`$ (Fox–Kravitz–Zhang, EJC 33(1) (2026) #P1.56, §1.3; they prove $`H+1\le\nu(H)\ll H^3`$ for $`H\ge3`$, Theorem 7, and ask for the asymptotics in §4). **Theorem.** $`H^{3/2}\ll\nu(H)\le24(H+1)^2`$. The lower bound is proved below (details of the strip and affine-piece lemmas in [`supporting/density-race-superlinear-lower.md`](supporting/density-race-superlinear-lower.md), [`supporting/root-race-affine-segments.md`](supporting/root-race-affine-segments.md) and [`supporting/density-race-affine-entropy-addendum.md`](supporting/density-race-affine-entropy-addendum.md)); the upper bound is the construction in [`supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md`](supporting/QUADRATIC-DIAMETER-SUMSET-RACES.md), applied with $`m_h=\pm1`$, $`K=H`$.

For the parameter ν(H) in [Fox–Kravitz–Zhang, EJC 33(1), §1.3, Theorem 7](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i1p56/pdf/#page=3), we prove
    ν(H) = Ω(H^(3/2)).
The prior published lower bound is H+1. The previous internal Ω(H^(3/2)/√log H) bound is superseded. The upper bound remains O(H²); this is not the sharp asymptotic and earns no full-target credit.

## Dichotomy by the size of the *two-fold sumset*

Fix L=floor(ηH) with a small positive absolute constant η, and N=floor(c H^(3/2)) with c>0 to be chosen after η. Only signs on the suffix h=ceil(H/2),…,H are needed. Every set considered is a subset of [0,N]∩Z (handle empty and singleton sets as constant sequences). Classify by |A+A|≤L or |A+A|>L.

**Small two-fold sumset.** In [Liu–Mattos–Szabó, Theorem 1.4](https://arxiv.org/html/2407.04492v2) take Y=[0,N]∩Z and G=Z. Here β=1, and L≫(log(N+1))², so the number of such sets, without specifying their cardinality, is at most 2^(L/2+o(L)). This also bounds their number of size sequences. No count by |A| is needed. Alternatively use Campos 1811.05793 Thm 4.2 with fixed ε, as in the independent addendum.

**Large two-fold sumset.** Translate and divide by the gcd of the differences; neither move changes any |hA|, including |2A|. The normalized set starts at 0, ends at D≤N and generates modulo D. For U=A mod D, every residue receives at most three representatives from the integers in 2A⊂[0,2D], so |2U|>L/3. Put R=2ceil(6N/L). The generating set 2U contains U (because 0∈U). Its R/2-fold sumset fills Z/DZ: otherwise its stabilizer J is proper and Kneser's theorem gives
    |(R/2)(2U)| ≥ |J| +(R/2)(|2U+J|−|J|) ≥ |J| +(R/2)|2U|/2 > D,
since 2U meets at least two cosets of J. This is a covering radius in **original A terms**, so each residue has a representative in R A words between 0 and RD. Consequently every integer in [RD,(h−R)D] is in hA. Take the uniform short-step cutoff B=ceil(8RN/H). Here R=O((c/η)√H+1) and B/H=O(c²/η)+o(1), so R≤H/8 and B≤H/32 for the needed choices.

This central interval and short-step cutoff are exactly the inputs of the audited strip grouping and affine pieces lemmas (density-race-superlinear-lower.md, root-race-affine-segments.md, density-race-affine-entropy-addendum.md). The proofs only require a modular coverage radius and the bounds on B and R; there is no further assumption on |A|. Thus a large-sumset sequence h↦|hA| is affine on consecutive runs outside O(B) exceptional integer times of the suffix. This follows by representing each fringe as a union over anchors with at most H/8 summands larger than B and then merging long core intervals at the initial suffix time; per moving overlap or cap event, the static/moving fringes can interact for O(m) times at normalized small-step span m. The number of groups over all residues is O(B/m).

## Sign budget

Write T for the suffix length, S=O(B+1) for the union bound on exceptional times for a pair. With S≤T/2, choose the exceptional set in exp(O(S log(1+T/S))) ways and its signs in 2^S ways. On an unmarked run of length t, a difference of two affines permits at most 2(t+1) strict sign words. Against a single fixed arbitrary reference size word (the small-sumset member of a mixed pair), there are at most (t+1)² possible sign words for an affine, by the arrangement of t lines in its two parameters. AM–GM bounds the total across all runs by exp(O((B+1) log(1+H/(B+1)))). Thus large–large contributes this many signs, small–large at most twice this times 2^(L/2+o(L)), and small–small at most 2^(L+o(L)). First choose η small, then decrease c until c²/η is sufficiently small. Since x log(1+1/x) tends to zero as x→0, their combined total is smaller than 2^T, whence at least one sign pattern is missing for N=floor(c H^(3/2)). This proves the claimed log-free bound.

The conceptual improvement is that the high-entropy case is detected by additive growth, which simultaneously gives the shorter modular covering radius. It is not a change to the ramp-carrier construction. The pairwise arrangement treatment allows all shapes, singleton/empty sets, and unequal diameters.

Independent audit: [`supporting/density-race-log-free-audit.md`](supporting/density-race-log-free-audit.md) confirms the modular counts, untied affine segment count and the uniform unrefined theorem, with a second route via Campos. Exact ID/title plus native Sniper/Omega/Open Math Results/Left to Solve indexes and nearest measurable/single-h results gave no matching earlier integer universal bound. This is not a priority guarantee.

## Prior work and what is new

*Added by the verification campaign (2026-12).*

- **Source.** Fox–Kravitz–Zhang, *Finer control on relative sizes of iterated sumsets*, EJC 33(1) (2026) #P1.56 (arXiv:2506.05691). Theorem 7 gives $`H+1\le\nu(H)\ll H^3`$: the lower bound from the effective Khovanskii theorem of Granville–Walker (their Theorem 9), the upper bound from their Theorem 2. Their proof of $`\kappa(H)\ll H`$ (Theorem 6) already uses gap-carrier sets with $`\alpha_r,\beta_r`$ gaps of length $`r`$, diameter $`D\ll H^2`$, and buffers $`X_D`$ with $`X_D+X_D=[0,2D]`$, but places them at offset $`10HD`$, which costs a factor $`H`$ in diameter. Section 4 says the upper bound on $`\nu(H)`$ "seems particularly ripe for improvement". Earlier related work: Kravitz, arXiv:2412.18598 (all sign patterns are possible); Péringuey–de Roton, arXiv:2505.11233.
- **Ingredients of the lower bound:** Kneser's addition theorem (iterated form $`|X_1+\dots+X_R|\ge\sum|X_i+J|-(R-1)|J|`$ with $`J`$ the stabilizer of the sum); Granville–Walker, *A tight structure theorem for sumsets*, arXiv:2006.01041, Theorem 1 (structure of $`NA`$ for $`N\ge b-\ell`$); Liu–Mattos–Szabó, *On the number of sets with small sumset*, arXiv:2407.04492v2, Theorem 1.4 (at most $`2^{(m+\beta)/2+o(m)}`$ subsets of an $`n`$-set with $`|A+A|\le m`$ when $`m\gg(\log n)^2`$; $`\beta=1`$ in $`\mathbb Z`$), or alternatively Campos, arXiv:1811.05793, Theorem 4.2.
- **What is new here:** the first superlinear lower bound $`\nu(H)\gg H^{3/2}`$, by a dichotomy between few sets with small doubling and a piecewise-affine description of $`h\mapsto|hA|`$ for sets with large doubling; and the upper bound $`\nu(H)\le24(H+1)^2`$ obtained by letting the higher sumset layers of the Fox–Kravitz–Zhang construction overlap. A search of arXiv (2024–2026) found no later bound on $`\nu(H)`$.
