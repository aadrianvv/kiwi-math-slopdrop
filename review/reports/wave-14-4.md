---
id: Wave 14.4
rank: 1607
path: results/posets-and-topology/wave-14-4-lambda-sphere-nonpolytopality/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
correctness_basis: Lean
scope_change: none
prior_work: NEW-EXTENSION — Pfeifle (arXiv:2012.11500, Thms 5.11–5.14) proved the Δ family the same way; Λ³₅, Λ³₆ ≅ Δ³₅, Δ³₆ already covered
replay: formalization/replays/check-wave14-4-cold.sh — strict 22-module cold replay, 40 allowed-axiom reports
computation_role: MIXED for the original written proof; SANITY-ONLY for the Lean closure
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (external: Novik–Zheng 2020 Prop. 4.1; Pfeifle's certificate method)
summary: Two finite Plücker sign certificates (Λ³₅, Λ⁴₆) that use only facets surviving the recursion, plus Novik–Zheng face-link descent, correctly show every Λᵈₙ with d≥3, n≥d+2 is non-polytopal; re-verified independently, credit to Pfeifle's method added.
---

## 1. Statement reviewed

Novik–Zheng, arXiv:2005.01155, Problem 9.1 (quoted verbatim in the proof file): for d ≥ 3 and
n ≥ d+2, which of the cs spheres Δᵈₙ, and which of the Λᵈₙ, are boundary complexes of (not
necessarily cs) polytopes? The second question was recorded as open in v2 (Jan 2022).
Λᵈₙ = lk({1,2}, Δᵈ⁺²ₙ₊₂) (Definition 4.1), a cs, cs-⌈d/2⌉-neighborly d-sphere on
W_n = {±3,…,±(n+2)}. **Claim:** for all d ≥ 3 and n ≥ d+2, Λᵈₙ is not isomorphic to the
boundary complex of any convex (d+1)-polytope; Λᵈ_{d+1} is the cross-polytope boundary. This is
exactly the range of the source question, so the entry answers it completely ("none").

## 2. Proof read

1. **Facet-sign premise** (in a realization, sign[F v] is the same for all v ∉ F, and coherent
   across facets via the fundamental cycle). OK, but the coherence was asserted only; I wrote out
   the proof (adjacent-facet computation s(F)s(G) = −(−1)^{i+j} = c(F)c(G), then strong
   connectivity) in the file. Checked the verifiers' convention ([sorted(F,v)] = ε·c(F)·sgn(F,v))
   against it, and numerically: on 30 random simplicial polytopes in dims 3–5 the product
   sign·c is one global constant.
2. **3-term Grassmann–Plücker inference** ([Iab][Ice] − [Iac][Ibe] + [Iae][Ibc] = 0; two
   terms of equal strict sign force the third strictly opposite). OK. Nonzero-ness is only
   propagated along edges between brackets already known strictly nonzero — OK.
3. **Certificates.** Replayed with the bundled verifier and with an independent one written from
   the sources (signed union-find; each relation record additionally evaluated numerically as an
   identity on random vectors, which tests the sorting-sign bookkeeping). Both reach the
   contradiction: (3,5) 54 facet premises + 37 relation steps; (4,6) 107 + 55. All premise facets
   lie in Λ³₅∩Λ³₆ resp. Λ⁴₆∩Λ⁴₇ (16/30 and 44/60 retained) — OK.
4. **Construction correctness.** My own implementation of Definition 2.6 equals the bundled one
   for d ≤ 7, n ≤ d+5, and Δ⁴ₙ (6 ≤ n ≤ 10) equals Pfeifle's independent explicit facet list
   (proof of his Thm 5.13). Λᵈₙ verified cs, orientable pseudomanifold, cs-⌈d/2⌉-neighborly on
   W_n for d ≤ 6, n ≤ d+3. OK.
5. **Propagation to all n** (d = 3, 4): deleted facets at step M → M+1 are exactly the facets of
   ±B^{D,⌈D/2⌉−1}_M, all containing ±M (top-level cone clause; the exceptional clause needs
   i = ⌈D/2⌉). So retained facets survive forever. Orientation: the cone-replacement cycle
   argument is correct; I made it explicit, and noted the link orientation c_lk(G) = c(G∪{1,2})
   (moving 1,2 past the same negatives is even). Checked numerically up to n+6. OK.
6. **Descent to d = 3, 4.** NZ 2020 Prop. 4.1 (opened, arXiv:1907.06115): for k ≥ 2,
   n ≥ 2k−1, lk({n,n+1},Δ^{2k−1}_{n+1}) = Δ^{2k−3}_{n−1} = lk({n,n+1,n+2},Δ^{2k}_{n+2}).
   Hypotheses reduce to n ≥ d+1 in both parities — satisfied. Links commute (faces disjoint from
   {1,2}). Odd d ≥ 5 → d−2; even d ≥ 6 → d−3 (odd); n−d preserved. Face links of simplicial
   polytopes are polytopal. OK. Sample identities checked for 5 ≤ d ≤ 9.
7. **n = d+1**: cross-polytope, verified d ≤ 7. OK.

## 3. Edge cases and hypotheses

- n = d+2 included (base certificates are at n = d+2). d = 3, 4 bases; d = 1, 2 outside the
  question (polytopal). Λ³₄ (cross-polytope) gives no contradiction in the discovery search
  (negative control); random polytopes give none either.
- The theorem excludes all polytopes, not only cs ones (no symmetry is used).
- Uniformity in n comes from the retention argument, not from computation.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Novik–Zheng, arXiv:2005.01155v2, Problem 9.1, Def. 2.6, Def. 4.1, Thm 4.2, Lemma 5.3, remark after Thm 5.7 | question, objects, Λ³ₙ≅Δ³ₙ (n≤6) | opened and read (also NSF-PAR copy, same Problem 9.1) |
| Novik–Zheng, Adv. Math. 370 (2020) 107238 = arXiv:1907.06115, Prop. 4.1 | descent | opened and read (arXiv) |
| Pfeifle, arXiv:2012.11500v1, Ex. 1.1, Thms 5.11, 5.13, 5.14, Rem. 5.15 | method, Δ-case, Δ⁴ₙ facet list | opened and read |
| Gouveia–Macchia–Wiebe, arXiv:2109.15247 | related certificates for Δ³ₙ | opened (abstract, table) |
| McMullen–Shephard 1968 | context only (in source) | not opened; not used by the proof |

## 5. Prior work

Queries: arXiv API (`"centrally symmetric" AND neighborly AND realizable`;
`"non-realizab" AND "centrally symmetric"`; `Novik AND Zheng AND polytopal`; `"cs-neighborly"`),
web search (Novik Zheng Λ spheres non-realizable Problem 9.1; Pfeifle Plücker certificates
published version). Hits by these searches that cite the Novik–Zheng papers (2008.12503,
2505.20699, 2607.20717, 2208.02071, 2407.19693) are, by title, on other topics (stresses, missing
faces, squeezed balls, transversals); I did not read them in full. No earlier treatment of the Λ
family found. The method is entirely Pfeifle's (certificates,
"certificate avoiding ±B survives the inductive construction", descent by NZ Prop. 4.1 — his
Thm 5.14 is credited by him to H. Zheng), and his Remark 5.15 suggests exactly this check.
Λ³₅, Λ³₆ were already covered (isomorphic to Δ³₅, Δ³₆ per NZ). Classification NEW-EXTENSION:
the new content is the two Λ certificates and the resulting classification of all Λᵈₙ.
GitHub public-repository comparison was not repeated (GitHub MCP unavailable in this session).

## 6. Reproducibility

Theorem-critical: verification of the two finite certificates (base cases). Sanity-only: link
identity samples, retention beyond n+1. Code review of `replay_lambda_certificates.py`: it
recomputes I and the four extra entries from the record, asserts the three terms are exactly the
canonical GP relation with the right signs, uses no floats, does not trust stored orientations,
and checks the final record is a contradiction; no hard-coded expected values. Commands run
(clean worktree):
- `python3 replay_lambda_certificates.py` — PASS, 0.3 s, output in REPLAY.md (sha256 5639…f7a2).
- `python3 independent_certificate_check.py` (new) — PASS, ≈ 8 s.
- `python3 search_lambda_signs.py 3 8` — no contradiction for Λ³₄, contradictions for Λ³₅–Λ³₇, 7 s.
Added `checks/independent_certificate_check.py`, `checks/REPLAY.md`, Reproducibility section.

## 7. Changes made

- ba0c217 [Wave 14.4] Quote Problem 9.1 and make the certificate argument self-contained
- 5f838bb [Wave 14.4] Credit Pfeifle's method and the known cases Λ³₅, Λ³₆
- 09175f4 [Wave 14.4] Add independent certificate verifier and replay instructions

## 8. Open gaps and coordinator requests

No open gaps. Requested `catalog.tsv` credit-column replacement for Wave 14.4:

> Specific to Novik–Zheng’s Λ spheres (cross-polytope exception at n=d+1), not arbitrary centrally symmetric spheres. Method is Pfeifle’s (arXiv:2012.11500, Thms 5.11–5.14: Plücker sign certificates avoiding the deleted balls, descent via Novik–Zheng 2020 Prop. 4.1); Λ³₅, Λ³₆ ≅ Δ³₅, Δ³₆ were already covered. New: Λ certificates for Λ³₅, Λ⁴₆ and the classification of all Λᵈₙ (d≥3, n≥d+2).

## Ranked-closure campaign audit (2026-12-25)

Added `wave14_4_ranked_closure`, packaging both the exact `ConvexBoundaryRealization` iff at `n=d+1` and the stronger nonexistence of every later `AffineFacetRealization`. The definitions require actual labelled convex-hull geometry and strictly exposing hyperplanes, so the closure does not merely exclude one certificate format.

After warm-checking the wrapper and both large certificate modules, the strict 22-module cold replay exited zero with 40 reports using only `propext`, `Classical.choice`, and `Quot.sound`. Retention, link descent, and the initial cross-polytope construction are local theorems; large finite sign checks use `decide +kernel`. The original JSON/Python certificate replay was theorem-critical for the written proof but is not a Lean premise. See `formalization/WAVE14-4-SCOPE.md`.
