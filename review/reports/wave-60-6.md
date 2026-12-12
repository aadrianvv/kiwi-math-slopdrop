---
id: Wave 60.6
rank: 70
path: results/algebra-and-coding/wave-60-6-mo228710-anchored-factorizations/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — problem originates in Novaes, J. Phys. A 50 (2017) 075201 (arXiv:1601.08206), which defines but does not count these factorizations
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Lean checks the recursive listing for arbitrary targets; the skew-character count, read in full, is correct; the main fix is crediting Novaes's paper, from which the MO question arose.
---

## 1. Statement reviewed

Given π_A ∈ Sym([n]) and π_B ∈ Sym([n+1,n+m]) (composition right-to-left), the entry (i) gives a
recursion (delete the largest free label z) that outputs every ordered pair (τ₁,τ₂) with
τ₁τ₂ = π_Aπ_B and every cycle of τ₁ and of τ₂ containing exactly one element of [n], each pair
exactly once, valid for any target π ∈ S_{n+m}; (ii) proves
#pairs = (1/(n+m)!) Σ_λ f^λ Σ_{μ⊢n, μ⊆λ} χ^μ(π_A) χ^{λ/μ}(π_B) ∏_{□∈λ/μ} ct(□)²;
(iii) an evaluation bound 2^{O(√N)}poly(N); (iv) 150 pairs for the MO example.
Source: MO 228710 (Marcel, 18 Jan 2016, fetched via API): "Find all pairs … I just want to know if
anyone has seen a similar problem before … naming?" The entry answers the "find all pairs" part
(listing + count); the source has no further precise question. Header scope line is accurate.

**Lean.** SCOPES.md row → `KiwiLean/Wave60_6.lean`; final theorem `listing_exact_sameCycle`
(statement read): for a finite type covered by a finset A and a nodup list B disjoint from A, and
any target p, `(F,G) ∈ listing A B p ↔ (∀x, ∃! y ∈ A, F.SameCycle x y) ∧ (same for G) ∧ F*G = p`;
`insertPair_injective` gives the "each once" part. This is claim (i) exactly (Lean's `*` is
right-to-left, as in the file). Claims (ii)–(iv) are not in Lean. Badge 🟡 and "Checked scope"
text describe this accurately. No mismatch.

## 2. Correctness

Listing (i): read for coherence only (Lean). Read in full: (ii). X = Σ anchored τ = J_{n+1}⋯J_{n+m}
(each word Π(i_j j) gives a distinct anchored permutation by the insertion bijection) — OK;
count = [π]X² = (1/N!) tr_reg(π⁻¹X²) — OK; X acts on the seminormal basis vector v_T by
∏_{j>n} ct(T⁻¹(j)), which depends only on the shape μ of T|_[n], and span{v_T : shape(T|_[n]) = μ}
is the μ-isotypic part of Res_{S_n}, on which S_n×S_m acts by V^μ⊗V^{λ/μ} — OK. (iii) read for
coherence: partition counts 2^{O(√N)}, magnitudes ≤ N! have O(N log N) bits — OK; it is an aside.
(iv) recomputed by the bundled direct filter (independent of the recursion), see §6.

## 3. Edge cases and hypotheses

m = 0 (target must be id; one pair) is the recursion's base case. π_B with fixed points is allowed
(the source allows arbitrary π₂; Novaes's application needs fixed-point-free complements —
the formula covers both). Cells of content 0 in λ/μ kill a term, consistent with z needing a
partner.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| MO 228710 | the question | opened (API body + comments) |
| Novaes, arXiv:1601.08206 / J. Phys. A 50 (2017) 075201 (added) | origin, definition of F(π,χ) | opened; §1.2.2, Thm 2, eq. (9), §3.3 read |
| Left to Solve mo-228710, PR 81858 | prior Lean proof of the single example, marked mis-stated | Left to Solve page opened (confirms: 2026-11-29, "formal statement does not say what the problem says"); GitHub PR not reachable |
| Jucys–Murphy content eigenvalues, Young's seminormal form, Murnaghan–Nakayama, LR rule | (ii) | standard textbook facts |

## 5. Prior work

Queries: arXiv API `au:Novaes AND abs:permutations`, `au:Novaes AND abs:factorizations`; web search
"factorizations permutations 'exactly one element' cycles Jucys-Murphy truncated unitary Novaes
character formula skew contents"; Semantic Scholar citations of arXiv:1601.08206 (6 citing papers:
2004.09266, 1812.06069, 1807.10240, 1904.13106, 2302.04311, Magee–Puder I — titles show none
counts these factorizations). Closest: Novaes 2016/2017, where the factorizations originate (not
cited before this review); Matsumoto–Novak (monotone factorizations / JM elements) is the
analogous machinery. No listing or character count for F(π,·) found. `NO-EARLIER-MATCH` for the
listing and the formula, with the problem credited to Novaes.

## 6. Reproducibility

`python3 checks/anchored-permutation-factorizations.py`: exit 0, 0.5 s, output
`465 small product cases checked by all three methods.` / `The original (123)(45678) example has
150 ordered factorizations.` Code read: `mul` is right-to-left; direct filter enumerates all
x ∈ S_N and tests x and x⁻¹p; the MN recursion tests border strips correctly (connected, no 2×2);
exact integer arithmetic with divisibility asserted. 465 = Σ_{N≤6} Σ_{n} n!(N−n)! confirmed.
Role: the "150" sentence relies on the direct filter (theorem-critical for that sentence);
the rest is sanity — hence MIXED. Added a Reproducibility section with command and output.

## 7. Changes made

- 33e6b52 [Wave 60.6] Credit Novaes (J. Phys. A 2017) as the origin of the factorizations
  (also added the Reproducibility section — one commit instead of two)
- (this commit) [Wave 60.6] Add review report — campaign header line

## 8. Open gaps and coordinator requests

None mathematical. Suggested `catalog.tsv` scope/credit column replacement:
"Problem from Novaes (J. Phys. A 2017, arXiv:1601.08206), who defines but does not count these
factorizations; prior Nov 29, 2026 Lean PR #81858 verifies one example (marked mis-stated).
Retained scope: all-input classification and character enumeration." Rank 70: no change suggested.
