# Second independent review of pemantle-tree-capacity
AI-generated referee draft, not peer reviewed.

## Part 1 (written BEFORE opening PROOF.md or the first referee's folder): no counterexample found
Source, arXiv:math/0404100 §5. Conjecture 1 is qualitative: P(Γ;B) > 0 implies cap_f(∂Γ) > 0, f(n) = 1/µⁿ(π_n B).
Conjecture 2: the law ν of ANY random witness ray has E^f(ν) < ∞. The bound P ≤ C·cap_f is a stronger form.

**Reduction used for the search.** θ = probability on pairs (ray of Γ, element of B),
J(θ) = ∬ K dθdθ, K((v,x),(w,y)) = 1{x,y agree up to level |v∧w|}/µ(prefix cylinder). The second-moment bound and the
lexicographically first witness give 1/min J ≤ P ≤ 2/min J for finite instances, so P ≤ C·cap_f is equivalent (up to 2)
to the deterministic inequality min_ν E_f(ν) ≤ C·min_θ J(θ).

| test | quantity | largest value |
|---|---|---|
| hill climb over all skeleton trees Γ, B (search.cpp, depth ≤4, up to 3 children) | P/cap_f | 1.6194 |
| caterpillar pairs with lock-and-key starts (cater.cpp, depth 8) | P/cap_f | 1.7563 |
| Bernoulli targets, depth 3 / 5 / 8 | P/cap_f | 1.5528 / 1.6695 / 1.7615 |
| families (i)-(iv), 1500 random pairs, exact rationals (families.py) | P/cap_f | 1.4268 (repetition target) |
| gradient search (pairopt.py, depth ≤10) | min E_f / J | 1.258 |
| explicit lock-and-key spine (spine.py), L = 5, 20, 100, 1000, 10⁵ levels | E_f(marginal of θ)/J(θ) | 1.25, 2.03, 3.02, 3.63, 3.95 |

Trend: in the caterpillar search every start, including lock-and-key starts (which begin at 0.83-1.13), climbs to or just below the
Bernoulli value of the same depth, and the Bernoulli values are bounded by 2 (Lyons). Lock-and-key, address and
repetition targets give smaller ratios than Bernoulli targets. No sign of growth beyond 2.
(The gradient climbs of growth.py often stop at poorer local maxima, 1.30-1.74; none exceeds the Bernoulli value.)
min E_f/J does exceed 1, so B is not always dominated by a Bernoulli set of the same profile.
The marginal of an arbitrary θ can lose a factor tending to 4 (spine: exit mass ε per level, exit cells of relative
weight α = 2ε; heuristic limit 2/(1/2)); the loss is accounted for because small exits cost ε²/α and Σα ≤ 2Σε.

The search is numerical (floating point, small depth) except for families.py and the "exact" lines of spine.py, which
use rationals. It cannot exclude slow growth of the ratio; it gives no hint of it.

## Verdict

| item | verdict |
|---|---|
| Lemma 1, Lemma 2, Lemma 3 | correct |
| Theorem B (𝓔 ≤ 41000·J) | **correct** |
| Conjecture 1, as P(Γ;B) ≤ 82000·cap_f(∂Γ) | **correct** (proved) |
| Conjecture 2, as 𝓔_f(ν) ≤ 16·82000·P(Γ;B) | **correct** (proved) |

No repair is needed. Changes of presentation are listed at the end.
Blindness: Part 1 was finished first. PROOF.md now ends with a summary of the first referee's findings, so I saw that
verdict while reading the proof. I fixed my own verdict before opening the folder pemantle-review/.

## Part 2: the proof

**Theorem B, exactly.** Let ν(w,dy) = h_w(y)µ^N(dy) on Γ_N × S^N with h_w bounded, h_w ≥ 0, h_w = 0 off D_N = π_N(B).
Let h_{w|k} be the density of the first k labels under ν(w,·). With k = |w∧w'|,
J(ν) = Σ_{w,w'}∫h_{w|k}h_{w'|k}dµ^k and 𝓔(ν) = Σ_{w,w'}ν(w)ν(w')/p_k. Then 𝓔(ν) ≤ 41000·J(ν).
It holds for all such ν, not only for first-witness laws.

**Line by line.**
- *Lemma 1.* In depth-first order no leaf up to w lies below the branch vertex b, so the last N−k labels of Y_{w'} are
  fresh given {w*=w} and Y_w. The first k labels are shared. J is twice the ordered sum minus the diagonal. Correct.
  D_N is analytic, so universally measurable; the Borel version of h_w vanishes pointwise off D_N, which (1) needs.
- *Identities (2)-(4).* Rederived. H_k^− has density h_c^− on {w_{k+1}=c}, and E[U_{k+1}] = ∫u². J = |ν|E[Σd+H_N]
  = |ν|(|ν|+EΣa), so (3) holds.
- *Lemma 2.* Two good descendants separating at level i with k ≤ i < j both have H_i^− ≥ 0.75h at the same prefix y',
  so h_u(y') ≥ 1.5h > 1.25h. The window at H_i^− is part of G_{k,j}, and y' is common because z is fixed. Correct.
- *Lemma 3.* The exit step is counted for both kinds of move. For u ≥ 2: u ≤ 2(u−1)² and u(u−1) ≤ 2(u−1)². The four
  constants are 12, 8/3, 12, 360. The martingale bound is 9·2(1+ε)/ε² = 360. The sum is below 400. Correct.
- *n(v,y), (5).* Σ_m 2^{m/2}·(5/2)2^{−m} = 8.54 < 9. Correct.
- *(6).* The three cases (j finite; j infinite with q < ½; j infinite with q ≥ ½) are exhaustive; 1/(0.75·0.5) = 8/3.
- *Exchange after (6).* i < j(k,n_k+1) means p_i > 2^{−n_k−1}p_k. The bound on δ_k p_k^{−1/2} reduces to
  √p_k+√p_{k−1} ≤ 2√p_{k−1}. The coefficient is √2·2. The total is 9·800·4√2+1 = 40730. Correct.
- *Compactness (§3).* The truncated kernel is locally constant, masses converge to P_∞ ≥ P(Γ;B), and monotone convergence
  in K includes the diagonal value f(∞). A non-closed B is harmless because only A(Γ;B) ⊂ A_N is used. (A(Γ;B) itself
  is a projection of a Borel set along ∂Γ, hence measurable for the completion; the text should say so.)
- *§4.* If x ∈ D then A(Γ_D;B) occurs, also if x uses extra randomness. The layer-cake constant is 4^{j+1}·4^{1−j} = 16,
  and I_N < ∞ allows the division. Correct. A shorter route gives 4C: with u = U_N, cap_f{u ≥ t} ≤ I_N/t², so
  I_N = ∫σ(u ≥ t)dt ≤ ∫min(P, C·I_N/t²)dt = 2√(P·C·I_N), hence I_N ≤ 4C·P.

**Why the inequality survives lock-and-key instances.** At a vertex whose children use disjoint prefix sets, J gains
nothing and 𝓔 does. If mass ε leaves through a prefix set of relative size α, the exit costs J about ε²/α, while keeping
the main part alive on the remaining 1−α forces f to grow by 1/(1−α), so Σα ≲ 2Σε. By Cauchy-Schwarz the exits cost a
fixed fraction of what 𝓔 gains. I found this in Part 1. Lemma 2 and the weight 2^{−n/2} are a rigorous general form of it.

**Tests of Theorem B and its lemmas** (`lemmas.py`, floats; output in `lemmas_output.txt`; first-witness laws computed
exactly up to rounding on explicit trees):

| instance | 𝓔/J | Lemma 2 lhs/rhs | C₁ needed (≤ 400) | constant needed in (6) (≤ 800) | (5) lhs/rhs |
|---|---|---|---|---|---|
| spine, hand-made ν, 10 levels | 1.319 | 0.67 | 3.9 | 2.3 | 0.14 |
| spine, first-witness law, 30 levels | 1.223 | 0.83 | 8.9 | 1.3 | 0.13 |
| repetition targets, first-witness | 1.000 | 0.80 | 2.5 | 1.0 | 0.27 |
| address targets on 3-1 trees, first-witness | 1.000 | 0.82 | 6.1 | 1.0 | 0.28 |
| worst of all, with 800 random cases | 1.319 | 0.97 | 15.0 | 18.8 | 0.33 |

J ≤ 2P held for every first-witness law. For arbitrary ν the spine with infinitely many side copies gives 𝓔/J = 3.00 at
100 levels (exact rationals) and 3.95 at 10⁵ levels, so C₀ ≥ about 4. The author's figure 1.03 is an artefact of tiny instances.

## Part 3: literature
- **Same conjecture, second source:** Conjecture 1 of Pemantle-Peres, "Critical random walk in random environment on
  trees" (arXiv:math/0404042, §4). They prove it for spherically symmetric Γ (Corollary 4.4) and for a class of B
  (Theorem 4.6), and show that P(B) ≤ P(S(B)) can fail (S(B) = Bernoulli target with the same level probabilities).
- Khoshnevisan (arXiv:0705.0140) "confirms Conjecture 1 of Pemantle and Peres (1995) for a large family of concrete
  target percolations". PROOF.md §6 omits both papers.
- Pemantle-Peres also ask whether P(S(B)) = 0 < P(B) can occur. Theorem 1 answers no: P(B) > 0 gives cap_f > 0, and the
  second-moment bound gives P(S(B)) ≥ cap_f > 0.
- Lyons-Peres online book: target percolation occurs only in the comment on Exercise 5.68; the conjecture is not there.
- **No proof or disproof found** in: OpenAlex (25 works citing the survey, about 45 citing the Pemantle-Peres paper;
  titles only), Semantic Scholar citations (start of the list), arXiv (three queries, all returned nothing, which may be a
  fault of the query), zbMATH (two queries), four web searches, one restricted to hexagonmath.org and zenodo.org.
- **Not reached or not usable:** Crossref (one failure, one irrelevant answer); Salisbury 1994 and Evans 1992 not
  opened; hexagonmath.org's own search not used (robots.txt). This is weak evidence that the result is new.

## Comparison with the first referee (read last)
Same verdict on every item, and the same reading of Lemmas 2, 3 and the exchange. Independent agreement on: lower bound 4 for
C₀ (their Hardy family and my spine are the same mechanism), P/cap_f below 2 everywhere (1.77 there, 1.76 here), and the
missing prior work. Added here: min E_f/min J can exceed 1 (1.258), the climbs from lock-and-key starts that return to the
Bernoulli value, the heuristic Σα ≲ 2Σε, and the constant 4C in Theorem 2. I found no disagreement.

## Suggested changes to PROOF.md
1. Cite both papers above in §0 and §6, and add the corollary answering the Pemantle-Peres question.
2. Replace the 1.0329 remark in §5 by the spine family (C₀ ≥ about 4).
3. Optional: the 4C argument; one sentence on measurability of A(Γ;B).
The best constant in Theorem 1 is open here; the numerics suggest 2.

## Not checked
Formal verification; Salisbury's original problem; Lyons's constant 2 and the second-moment theorem (taken from the
sources); the limit 4 of the spine family beyond the numbers above; exhaustive small instances. The hill climbs find local
maxima only and are not reproducible proofs. A human expert should still read Lemma 2 and (5)-(6).

## Scripts
`search.cpp`, `cater.cpp` (g++ -O2; arguments n g t starts iterations seed, and n mode starts iterations seed),
`families.py`, `spine.py`, `lemmas.py` (numpy), `pairopt.py`, `pairopt2.py`, `growth.py` (need the `autograd` package on
the path set in line 4 of pairopt.py). Outputs: `*_output.txt`; the C++ figures are quoted in the Part 1 table only.
