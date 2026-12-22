# Twin peaks: distance between the two peaks of a random labelling

*AI-generated research draft. Not peer reviewed.*

**Source question.** K. Burdzy, S. Pal, *Twin peaks*, [arXiv:1606.08025](https://arxiv.org/abs/1606.08025), p. 1:
a uniform labelling of the 2-dimensional discrete torus with N vertices is conditioned to have exactly two
peaks, at K1 and K2. "Is it true that dist(K1,K2)/√N → 0 in probability as N → ∞? We conjecture that the answer
is 'no'." [Burdzy's Problem 9](https://sites.math.washington.edu/~burdzy/open_mathjax.php) asks the same on the
n×n square.

**Verdict: NOT SOLVED**, on the torus or on the square. The answer "no" is not proved here.
This file contains:
- a literature pointer to a recent partial result;
- exact and simulated data that strongly support "no";
- two proved reductions (sections 3 and 4) that isolate what is missing;
- explicit counterexamples to the natural symmetrisation proofs (section 5).

**Not claimed.** Any lower bound on the distance as a new theorem; the monotonicity in section 3; the
hypotheses (H1) and (H2) in section 4.

## 1. Literature

Y. Shmalo, *Twin peaks of a random labelling are almost linearly separated*, preprint dated 7 Dec 2026,
[doi:10.5281/zenodo.24943931](https://doi.org/10.5281/zenodo.24943931). It is not peer reviewed and declares its
proofs AI-produced. It states, on the n×n square, that ρ > cn/(log n · log log n) outside conditional probability
exp(−c'n/log log n), and on the torus (Remark 4.3) that ρ > cn/(log n)². It says explicitly that Burdzy's question
stays open. I read all of it and found no error in its Sections 2–3 (the part used for the torus). I did not
independently re-derive its Section 4. No complete solution was found in a web search.

The two earlier drafts in this repo (`burdzy-pal-lattice-peakless-entropy-and-bulk-boundaries.md`,
`burdzy-pal-few-peak-lattice-spatial-rank-large-deviations.md`) control probabilities only up to exp(o(N)),
N = n². The distance question lives at scale exp(O(n)), so they cannot decide it, as they say themselves.

## 2. Notation and data

Torus of side n ≥ 3, N = n². g = P(the only peak is 0). f(z) = P(the peaks are exactly 0 and z).
p₁ = Ng, and p₂ = (N/2) Σ_z f(z). |z_i| is the cyclic size of a coordinate.

Exact values of f(z)/g (full enumeration by dynamic programming in double precision, printed to 5 decimals;
`torus_exact.cpp`), rows |z₁|, columns |z₂|:

    5x5:   *        0        2.91918         4x6:   *        0        4.44912   8.37684
           0        1.54865  5.60194                0        1.49712  7.25943  11.96483
           2.91918  5.60194 11.85094                1.32079  3.41700 10.67262  16.23388

In every torus computed (4×4, 3×6, 4×5, 3×7, 2×10, 4×6, 3×8, 5×5) f is nondecreasing in |z₁| and in |z₂|.

Simulation (`mcmc_explore.cpp`; exploratory, no error bars; the n = 5 output agrees with the exact table, and
for n = 6, 8 a near start and an antipodal start gave the same figures; at n = 10 the second run gave 800 instead
of 960 for the ratio, with a similar distance law). Law of max(|z₁|,|z₂|):

| n | p₂/(N p₁) | distance 1, 2, 3, ... |
|---|---|---|
| 5 | 2.21 | .056 .944 |
| 6 | 6.75 | .015 .401 .584 |
| 8 | 72.8 | .001 .051 .430 .518 |
| 10 | 960 | .000 .005 .078 .448 .470 |
| 14 | no one-peak state visited | .000 .000 .001 .013 .112 .451 .423 |

So p₂/p₁ appears to grow like e^{cn} with c a little above 1, and macroscopically close pairs appear to be
exponentially rare. The expected answer is "no", in a strong form.

## 3. Reduction A: approximate monotonicity is enough

**Proposition A.** Suppose there is K such that for infinitely many n, f(z) ≤ K f(z') whenever |z_i| ≤ |z'_i| for
i = 1, 2. Then the answer to the torus question is "no".

*Proof.* Let 0 < ε < 1/4 and m = min{f(z') : |z'₁|, |z'₂| ≥ εn}. Every z with max|z_i| ≤ εn has f(z) ≤ Km, and
there are at most (2εn+1)² of them. At least (n − 2εn − 1)² points z' have both coordinates ≥ εn. So
P(max|z_i| ≤ εn | two peaks) ≤ K((2ε+1/n)/(1−2ε−1/n))², which is below 1/2 for small ε and large n. ∎
(m > 0, since any two non-adjacent vertices can be the two peaks.)

The data satisfy this with K = 1. By reflecting across a line, K = 1 would follow from: *for x, y on the same side
of a mirror θ, f(x,y) ≤ f(x,θy)*. I could not prove this on the torus. Section 5 shows it is not a general fact
about reflection-symmetric graphs.

## 4. Reduction B: what blocks the direct comparison

**Clock formula** (Lemma 2.1 of the Shmalo preprint; proof read, and checked by `check_clocks.py`). For S ≠ ∅ let
H(S) = P(all peaks lie in S). For weights w ∈ (0,∞)^N let d(u,v) be the least total weight of a path from u to v,
both ends included. Then
H(S) = ∫ exp(−Σ_v min_{s∈S} d(s,v)) dw. For S = {x,y} write A_w(x,y) for the sum in the exponent, and A_w(x) for
S = {x}. The integrand for {x,y} splits a first-passage metric between two centres.

**Proposition B (geodesic shrinking).** Fix κ > 0 and x ≠ y. Let γ be the (a.s. unique) geodesic from x to y, |γ|
its number of vertices, D = d(x,y). Let Q be the event |γ|·(1 + log⁺(nD/κ)) ≤ κn. Then

  ∫_Q exp(−A_w(x,y)) dw ≤ (2κn+2) e^{2κn} H({x}).

*Proof.* Let i ≥ 0 be the least integer with 2^{−i}D ≤ κ/n, and let Q_i be the part of Q with this i. On Q_i
multiply the weights on γ by λ = 2^{−i}, giving w'. A path σ from x to y loses (1−λ)·w(σ∩γ) ≤ (1−λ)D, and γ loses
exactly (1−λ)D, so γ is still the unique geodesic. Hence w' determines γ, and then w, so the map is injective on
Q_i. It is linear with Jacobian 2^{−i|γ|} on each piece where γ is fixed. No distance increases, so
A_{w'}(x) ≤ A_{w'}(x,y) + N·d'(x,y) ≤ A_w(x,y) + κn. Since 2^i ≤ 2max(1, nD/κ), on Q we have
i|γ|log 2 ≤ |γ|(1 + log⁺(nD/κ)) ≤ κn. So the integral over Q_i is at most e^{κn}·e^{κn}·H({x}). As |γ| ≥ 2, only
i ≤ κn/(2 log 2) occur, at most 2κn+2 values. ∎

**Corollary (conditional).** The torus answer is "no" if, for some c > 0, κ < c/2 and ε > 0, along infinitely
many n:
- (H1) p₂ ≥ e^{cn} p₁; and
- (H2) P(dist ≤ εn and Q fails | two peaks) ≤ 1 − δ for a fixed δ > 0, where Q is read off from the weights
  under the density proportional to exp(−A_w(x,y)).

*Proof.* Summing Proposition B over at most N² pairs, with H({x}) = p₁/N, bounds the two-peak mass with Q by
N(2κn+2)e^{2κn}p₁ = o(p₂). (The integral for {x,y} also contains labellings with one peak, which only helps.)
So P(dist ≤ εn | two peaks) ≤ 1 − δ + o(1). ∎

Neither (H1) nor (H2) is proved. The known lower bound for log(p₂/p₁) on the torus is of order n/log n, from the
preprint. (H2) says that two nearby peaks are joined by a short geodesic of vertices that all have early times.

**Why the logarithm is hard.** Joining x to y by raising a *fixed* path of length ℓ costs about 2ℓ log n, because
typical vertices have clock weight of order 1 and must be brought down to order 1/N. This gives f(x,y) ≤ N^{ℓ+1} g
and nothing better, so it only excludes ℓ ≲ n/log n even given (H1). Heuristically the true cost is
O(ℓ log(n/ℓ)): the raised path makes other trunk vertices of the earliest-neighbour forest redundant at every
dyadic scale up to ℓ, at a gain O(ℓ) per scale. A proof has to capture this gain at all log ℓ scales with matching
leading constant. I found no argument that does.

## 5. Routes that fail, with explicit obstructions

`obstructions.py` and `hub_counterexample.py` check 1–4 in exact integer arithmetic.

1. **Reflection inequality on general graphs, mirror through vertices: false.** Left half 0..4 with edges 3-0, 3-1,
   4-0, mirrored, plus one mirror vertex joined to 0, 1, 2 and their images. With x = 1, y = 4 the counts are
   f(x,y) = 118800 > f(x,θy) = 109560.
2. **The same with the mirror crossing edges only: also false**, though random search on small graphs (up to 16
   vertices) found no violation. Replace the mirror vertex by a clique h₁..h_k with bonds h_i–θh_i and h_i joined
   to 0 and 1 (vertex 2 dropped). The ratio f(x,y)/f(x,θy) increases with k: 0.553 (k=5), 0.882 (k=20), 0.975
   (k=30), 1.0066 (k=35), 1.0326 (k=40). A proof on the torus must therefore use more than reflection symmetry.
3. **Induction through the growth process: false step.** One would like "moving a placed set to one side of the
   mirror (polarisation) does not increase the number of peak-free completions". On the 4×4 torus a placed set
   with 2322432 completions has a polarisation with 2358720.
4. **Fourier / negative-type route: false.** If f̂(k) ≤ g held for all k ≠ 0, near pairs could not dominate. On the
   4×4 torus f̂(1,1) = f̂(2,0) = 2.165 g. (The lowest mode is negative there: f̂(1,0) = −10.30 g.)
5. **Pointwise folding.** Fix the unordered pair of labels at each mirror pair {v,θv} and count the 2^{|H|}
   assignments. The desired inequality then fails for some label sets (found by random search on small grids), so
   an injection has to change the labels as well.
6. **Swapping two independent labellings on a region.** This would give a triangle-type bound
   f(x,y) ≤ C(f(x,w)+f(y,w)). If the region is a component of {L₁ > L₂}, the pointwise larger field keeps the
   no-peak property but the smaller field can acquire peaks along the boundary. Repairing them brings back the
   ℓ log n loss.
7. **Reflection positivity.** The factor 1{v is not a peak} is not of positive type across a mirror, so the
   standard chessboard estimates do not apply.

## 6. Files and reproduction

    g++ -O2 -o torus_exact torus_exact.cpp && ./torus_exact 5 5 1     # f(z)/g table (last argument 1 = torus)
    python3 -I check_clocks.py          # clock formula vs exact counts; "shrinking failures 0"
    python3 -I obstructions.py          # 118800 109560 ; 2358720 2322432 ; Fourier values
    python3 -I hub_counterexample.py 30 35 40   # ratio passes 1 at k=35 (several minutes)
    g++ -O2 -o mcmc mcmc_explore.cpp && ./mcmc 8 60 3 1   # exploratory simulation: n, millions of steps, seed, start

## 7. Suggested next steps

- Prove f(x,y) ≤ K f(x,θy) on the torus using planarity or the many available mirrors. Section 5 (1–2) shows the
  bad cases need a hub joining both halves almost simultaneously, which a planar grid may exclude.
- Prove (H1), i.e. remove the remaining logarithms from log(p₂/p₁).
- Prove (H2) by a multi-scale analysis of the first-passage metric.
