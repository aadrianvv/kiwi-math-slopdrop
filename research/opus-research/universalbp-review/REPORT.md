# Referee report on `universalbp/PROOF.md`

*AI-generated review. It is not a substitute for human peer review.*

**Claim under review.** Every bipartite permutation graph that contains all n-vertex bipartite permutation graphs as
induced subgraphs has at least c n² vertices (Conjecture 4 of Alecu, Lozin, Malyshev,
[*Critical properties of bipartite permutation graphs*](https://wrap.warwick.ac.uk/id/eprint/177691/)).

## Verdict: CORRECT

I looked for an error in every step and found none. No mathematical repair is needed. Section 4 below lists small points of
presentation and missing references. The one gap in this review is a GitHub repository that I could not open (Section 2).

## 1. Source statement and word model

I read the published PDF from the Warwick repository.

- **Conjecture 4 (p. 24)** reads: "The minimum number of vertices in a bipartite permutation graph containing all n vertex bipartite
  permutation graphs is Ω(n²)." The quotation in PROOF.md is accurate.
- **"Containing" means induced subgraphs, and the host must be a bipartite permutation graph.** Theorem 15, which the conjecture is
  meant to sharpen, says "contains all n-vertex bipartite permutation graphs as induced subgraphs". The remark after Conjecture 4
  says the paper restricts itself to the universe of bipartite permutation graphs.
- **Theorem 9** gives a letter graph representation with k ≤ ⌊n/2⌋+1 letters and decoder {(a_i, a_{i+1})}. For positions i<j,
  i ~ j iff (w_i, w_j) is in the decoder, so the *earlier* letter has the *smaller* index. Replacing a_t by −t gives
  W_i = W_j + 1, which is (1). The convention is right.
- **Fact 1.1, converse.** I rechecked the segment model by hand: |f(x)−f(y)|<1 for rows of different parity, no crossings for equal parity,
  distinct endpoints. It is right.
- **Reversal map.** Right. It negates rows and reverses time.
- **Computer check.** For n ≤ 7, the graphs of words on ⌊n/2⌋+1 letters are exactly the inversion graphs of 321-avoiding permutations
  (1, 2, 3, 7, 13, 34, 81 isomorphism classes). The reversal identity was checked on every word.

## 2. Literature

I found no earlier proof or disproof of Conjecture 4. I searched arXiv (listings through December 2026), the open web, and the citing works in
Semantic Scholar and OpenAlex. Semantic Scholar lists two, [arXiv:2609.28023](https://arxiv.org/abs/2609.28023) and [arXiv:2610.06482](https://arxiv.org/abs/2610.06482).
Both are on NP-completeness of lettericity; a text search of them for "universal" and "bipartite permutation" finds only the reference-list entry.

- [arXiv:2010.14467](https://arxiv.org/abs/2010.14467) (2020 preprint of the source) states the same conjecture.
- Atminas, Kitaev, Lozin, Valyuzhenich, [arXiv:1307.6192](https://arxiv.org/abs/1307.6192): a universal 321-avoiding permutation inside the class. An upper bound only.
- Albert, Engen, Pantone, Vatter, [*Universal layered permutations*, arXiv:1710.04240](https://arxiv.org/abs/1710.04240), **Conjecture 3**: for every n, some
  shortest n-universal permutation for Av(321) itself avoids 321. This conjecture fails for large n by the O(n^{3/2}) bound of
  [Bannister, Devanny, Eppstein](https://arxiv.org/abs/1310.3770) together with the n^{2−o(1)} bound of the source. Corollary 2 strengthens that.
- Engen and Vatter, [arXiv:1810.08252](https://arxiv.org/abs/1810.08252), and Gavoille and Jacques, [arXiv:2508.11585](https://arxiv.org/abs/2508.11585): a text search found nothing on this question.
- **Not read:** the GitHub repository [arowana92/321-avoiding-superpatterns](https://github.com/arowana92/321-avoiding-superpatterns). Its
  search-engine description says it is a Lean 4 disproof of Conjecture 3 above for n ≥ 5·10⁹, using a counting lower bound for avoiding hosts.
  GitHub access to it was not enabled in this session, and a request to attach it was declined by the permission system.
  The search excerpt quotes a lower bound of 14,583,269,520,732,094 for avoiding hosts. With n = 5·10⁹, n^{5/3} ≈ 1.462·10¹⁶
  and n² = 2.5·10¹⁹, so the number fits the n^{5/3} case (a = 3) of the source's Theorem 15 and not a quadratic bound.
  That is an inference from an excerpt. **Someone should open the repository before a novelty claim is made.**

## 3. The proof, step by step

### Section 2 (gadget): correct
I redid Lemma 2.2, all three cases of the up step, and all three cases of the down step by hand. Every adjacency used is right, including the existence of the
helper y_{e+2} (its row is at most ℓ+1). So are the vertex count ℓ+1+42h and the last argument: offsets never decrease, the
total change over 2h transitions is at most 2, so one of the first two copies of u has constant offset.

- `small_checks.py` enumerates the host rows of the local configuration and tests for cycles in the forced order. Exactly
  (type +, offset 0, a ≺ a' forced) and (type +, offset +2) survive, in both steps.
- `gadget_sat.py` tests Proposition 2.1 against **every** host, not samples. Only the image of P(u) in W matters, so for a fixed u the
  negation is a finite SAT instance (host rows, host order, no shifted copy of u in W or W⁻). Results:
  - full gadget, u = 01 and 0121: UNSAT;
  - all 21 walks with h = 4, 6, 8, with 3 repeats per block: UNSAT. That gadget is an induced subgraph of the one with 7, so
    this implies the claim with 7 repeats;
  - positive controls: forbidding only one of the two orientations is SAT for a suitable u, so the reversal is needed. With
    one copy of u instead of three the negation is SAT for h = 6 and h = 8, so the tripling is needed. Each witness host was re-checked separately.

  This replaces the requested test on random and adversarial hosts, because it covers all of them for these u.

### Section 3 (one step): correct
- **Joining the walk.** b_j+1 = b_{j'} is impossible as ℓ+δ ≥ 3. If the same window is chosen twice, b_j+1 is followed directly by b_j. The range [0,ℓ'), first term 0
  and last term 1 are right. The moves use at most (m+1)ℓ' ≤ 2mh letters.
- **Consumption of inner copies.** (2) is assumed for all shifts and all starting times 0 ≤ t ≤ N, so it applies at the random time at which a copy starts.
  The time intervals of successive copies are disjoint. Claim 1 follows, including the cases with infinite times.
- **Claim 2.** Given the history, τ_{i−1} is fixed and (j_i,a_i) is independent of it. The bound P(Z_i > x) ≥ 1 − x/B uses only Σ_j m_j ≤ x,
  so it holds for every host and every history. The case of fewer than ⌊x⌋ remaining letters is covered. X need not be an integer.
- **Azuma–Hoeffding.** It is applied to Z_i − E[Z_i | F_{i−1}], with Z_i in [0,B] and F_i-measurable. The exponent 2(εmB/2)²/(mB²) = ε²m/2 is right, as is (3).
- **Union bound.** The pairs (q, t_{q,g}) depend only on W. A row lies in at most ℓ'/δ of the sets R_q, and
  M_q/Δ_0 + 1 ≤ 2M_q/X, so there are at most 2N/(δκℓ) pairs. Classes with M_q < X need no estimate. All shifts are covered, since every s lies in one class.
- **Transfer to all (s,t).** The rounding loss is at most Δ_0 − 1 < Δ, also when τ_m(q,t*) < t. The algebra for κ' is right.
- **Consistency check.** A host containing tight copies of all possible u' would violate the conclusion, but it needs about (KA)^m letters. That is
  far more than the exp(ε²m/2) allowed by (ii).

### Section 4 (recursion): correct
I recomputed every inequality.
- (7) holds at a = 10⁷ (the first ratio is 15.4) and persists.
- (I2) and (I3) are preserved. K ≥ A follows from h_i ≥ (a+1)(ℓ_i+δ). Condition (ii) follows from m ≥ 7a³ − 1 ≥ 6a³.
- **First step.** δ = 1 and ℓ_1 = 2 cost a factor 3/2 once, which gives κ_2 ≥ 0.3.
- **Losses.** Both polynomial identities were confirmed symbolically. The a_i at least halve and all those used are ≥ C, so Σε ≤ 2/C however many
  scales there are. No constant depends on the number of scales.
- **Stopping rule.** I ≥ 2, and a_{I−1} < C gives x_{I−1} ≤ e^C and x_I ≤ 2C⁶.
- **Use of N ≤ n².** Only in condition (ii), as N/n² ≤ 1.
- **"n large".** Needed only for a_0 ≥ C, the existence of h_1, and n ≥ 4a_0⁷. These conditions do not depend on i.

`small_checks.py` replays the recursion with 60-digit arithmetic for ln n = 10⁷, 10⁹, e^{2·10⁶}, e^{10⁸} (one or two steps each) and checks these inequalities.

### Section 5 and Corollary 2: correct
- **Quantifiers.** The host W is fixed first and u is chosen for W̃ = W W⁻. This is legitimate, since a universal host contains P(u) for every u.
- **Counts.** |W̃| = 2N_0 ≤ n² is the case treated, and N_0 > n²/2 otherwise. P(u) has at most 43n+1 ≤ 44n ≤ n' vertices.
  Isolated vertices keep the graph in the class. Small n' are absorbed in c.
- **Corollary 2.** The inversion graph of a 321-avoiding permutation is a triangle-free permutation graph, hence bipartite. Pattern
  containment gives an induced subgraph. Right.

### Section 7 of the task: attempts at a contradiction
- **Upper bounds.** The source notes that H_{⌊n/2⌋+1,n}, with about n²/2 vertices, is universal. No conflict.
- **O(n^{3/2}) superpatterns for Av(321).** They contain 321, so they are not words in the sense of Fact 1.1 and Proposition 2.1 does not apply. No conflict.
- **Bounded number of rows** (for example chain graphs, with linear universal graphs). Property P gives only κhℓ with ℓ bounded. No conflict.
- **Simulation of Property P** (`sim.cpp`, random shifts and starting times). Hosts: ascending and descending staircases, i.i.d. rows, bursts over the windows in
  cyclic, reverse and random order, and tight copies of independent walks. The bound held in every sample:

| run | host letters | smallest usage / proved bound | hosts where the walk finished |
|---|---|---|---|
| one step, A = 3 | 2·10⁶ | 8.1 | all 7 |
| one step, A = 10 | 6·10⁷ | 2.3 | all 7 |
| two steps, A = 3 | 4.4·10⁸ | 60 | 5 of 7 (hosts 3 and 6 were never exhausted by the walk, so they test nothing) |

  Negative control: for A = 10, a host packed with the chosen walk itself uses only 0.15 of the bound. So the bound can fail for a walk that
  is not chosen after the host, as expected.

## 4. Minor points (no effect on correctness)

1. **Header, "Not claimed".** Add Conjecture 3 of arXiv:1710.04240, arXiv:1307.6192 and the GitHub repository above to the literature statement.
2. **Fact 1.1.** Say explicitly that in the source the earlier letter has the smaller index, since the sign change depends on it.
3. **Lemma 3.2, conclusion.** Add that μ(R_q;0,·) grows by 0 or 1 at each time. This is why t_{q,g} exists and why μ(R_q;t*,t) ≤ Δ_0 − 1.
4. **Lemma 3.2, Claim 2.** "Needs more than x letters" means at least ⌊x⌋+1 letters.
5. **Section 4, new κ.** In "εℓ_i ≥ n/(2a_{i−1}x_{i−1}) ≥ 1", add a_{i−1} ≤ a_0, which gives the condition n ≥ 4a_0⁷ quoted at the end.
6. **`check_steps.py`.** Its comments use old lemma numbers (2.1, 2.2, 3.2, 3.3). Its test of Proposition 2.1 uses only rotations and
   reversals of the pattern; `gadget_sat.py` here is stronger.

## 5. What was not verified

- The GitHub repository in Section 2.
- Journals and theses not indexed by the services searched. The literature search cannot prove absence.
- Nothing here is a formal (proof-assistant) verification. Sections 3 to 5 rest on hand checking; the simulations only illustrate them.
- The proof of Theorem 9 was read but not refereed. Its content is also covered by the universality of H_{n,n} (Lozin and Rudolf, not consulted directly) and was confirmed for n ≤ 7.

I read `check_steps.py` only after finishing the tests above. I then ran it, and it gives the output stated in PROOF.md.

## 6. Rerun

From this folder, with Python packages python-sat, networkx, sympy, mpmath:

    python gadget_sat.py                        # about 2 minutes; last line ALL EXPECTED
    python small_checks.py                      # about 10 minutes; stops with an assertion if a check fails
    g++ -O2 -o sim sim.cpp
    ./sim 0 2000000 3; ./sim 0 60000000 10; ./sim 1 440000000 3     # about 4 minutes, 450 MB

Recorded outputs: `gadget_sat.out`, `small_checks.out`, `sim.out`.
