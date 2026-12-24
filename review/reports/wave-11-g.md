---
id: Wave 11.G
rank: 208
path: bijections-and-methods/wave-11-g-catalan-2018-descent-bijections/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — equidistributions are Baril–Kirgizov–Vajnovszki 2018 (Thms 4, 7, 8); no earlier explicit descent-preserving bijections found; closest is an auxiliary 213/312 bijection (no descent claim) in Baril–Mansour–Ramírez–Shattuck, Contrib. Discrete Math. 2026
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The three requested length- and descent-preserving bijections C_n(001)→C_n(012), C_n(101)→C_n(120), C_n(102)→C_n(201) are correct (argument read; exhaustive check through n = 13 added); two of them are the maps induced by the source's own first-return grammars.
---

## 1. Statement reviewed

Catalan words (0-based, w_1 = 0, w_{i+1} ≤ w_i + 1), classical pattern containment with equal letters
respected, des = number of i with w_i > w_{i+1}. Claim: for every n, explicit maps
f: C_n(001) → C_n(012), Φ: C_n(101) → C_n(120), Ψ: C_n(102) → C_n(201) are bijections preserving des.

Source: Baril–Kirgizov–Vajnovszki, Discrete Math. 341 (2018) 2608–2615 (arXiv:1803.06706; author PDF at
kirgizov.link opened), §4 Final remarks: "for any k ≥ 0, the set of fixed length Catalan words with k
descents avoiding p = 001 is equinumerous with those avoiding q = 012, and a natural question that arises
is to find a constructive bijection between the two sets; and similarly for (p, q) = (102, 201), see
Theorem 7, and for (p, q) = (101, 120), see Theorem 8." The entry answers exactly these three requests
(not the further remark that other sequences "deserve bijective proofs"). Title and scope do not
overclaim. A precise Statement paragraph was added to the proof file. No Lean badge.

## 2. Correctness

Read the whole argument for coherence and checked the grammar claims against the source's proofs of
Theorems 4, 7, 8:
- 001: 001-avoiders are exactly 0 1 ⋯ h h^{a_h} ⋯ 0^{a_0} (source: w = 0(w′+1)0^k recursively) ✓;
  012-avoiders are exactly the binary words starting with 0 ✓; the map to 0 1^{a_0} 0 1^{a_1} ⋯ 0 1^{a_h}
  is a bijection with descents = #{i < h : a_i > 0} on both sides ✓. It coincides with the map induced by
  the two first-return equations.
- 101/120: source grammars — 101 branch: w′ ∈ C(101)∖{ε}, w″ ∈ C(01)∖{ε} (constant); 120 branch: w′
  constant, w″ ∈ C(120)∖{ε}; d = d(w′) + d(w″) + 1 in both ✓. Φ exchanges the children at every branch ✓.
- 102/201: source grammars — 102 branch: w′ ∈ C(102)∖{ε}, w″ binary nonempty; 201 branch: (w′ constant,
  w″ ∈ C(201)) or (w′ nonconstant 201-avoider, w″ constant) ✓ (entry's description agrees). Ψ: constant
  tail → (constant inner, Ψ(u) tail); tail 0^p 1^q b → inner Ψ(0^p u⁺ b), tail 0^q. Checked that
  0^p u⁺ b is a nonconstant 102-avoider shorter than the input, that Ψ preserves constancy (so the output
  branch is legal), and that the inverse recovers p, u, b from the inner child's leading zero run, first
  positive excursion and remainder ✓. Descent counts: des(u) + 1 + des(b) + [b ≠ ε] on both sides ✓.
- Independent exhaustive check (my own implementation of the three maps exactly as written, plus Φ⁻¹):
  for every n ≤ 13 each map sends C_n(p) into C_n(q), preserves des, is injective, and its image has
  size |C_n(q)| (2^{n−1}, F_{2n−1}, (3^{n−1}+1)/2 — the source's counts). Pattern containment was
  cross-checked against brute force over all triples for n ≤ 8.
No issue found. The written arguments are terse ("by inspection"), but complete enough together with the
source's grammars; the exhaustive check removes residual doubt for small sizes.

## 3. Edge cases and hypotheses

Empty word fixed; unary nodes (one child empty) handled by recursion on the same side; n ≤ 2 trivial.
The 102 map's case b = ε (tail 0^p 1^q) is covered (descents des(u) + 1). Conventions (0-based letters,
classical patterns) match the source.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Baril–Kirgizov–Vajnovszki, Discrete Math. 341 (2018) 2608–2615, Thms 4, 7, 8, §4 | question; first-return grammars | opened and read (author PDF); journal data via Crossref |
| Baril–González–Ramírez, Math. Comput. Sci. 18 (2024) art. 1, §4.2 | distinction only | opened (author PDF), bijection sections read; year/venue via Crossref (entry's "2024" correct) |
| Baril–Ramírez, Adv. Appl. Math. 149 (2023) 102551 | distinction only | arXiv:2302.12741 opened; bijection passages read; DOI resolves (Crossref) |
| Baril–Mansour–Ramírez–Shattuck, Contrib. Discrete Math. 21(2) (2026) 19–56 (added) | distinction only | author PDF opened, §2 bijection read; DOI via Crossref (published 12 Oct 2026, received July 2024) |

## 5. Prior work

Queries: arXiv API `abs:"Catalan words" AND abs:bijection` (5), `abs:"Catalan words" AND abs:descent` (5),
`abs:"Catalan words" AND abs:avoiding` (7), `abs:"Catalan sequences" AND abs:pattern` (0); full texts of
1912.10447 (Baril–Khalil–Vajnovszki, pairs of patterns), 2302.12741, 2405.12435 (Mansour–Shattuck, vincular),
2404.05672, 2405.05357 grepped for "bijection" and the three pairs — none gives a bijection for these
single-pattern pairs (Baril–Ramírez 2023 has descent-preserving maps 001↔011 (citing Ramírez–Rojas-Osorio),
C(=,≤)↔C(≤,=), C(≥,≥)↔C(<,<) etc.). Mansour–Shattuck, Filomat 31 (2017) 543–558 ("Catalan sequences", a
different object) opened: no match. Zenodo API: `"Catalan words" AND bijection` (1, unrelated Fishburn-tree
note), `"Catalan words" AND descents` (0), `"1803.06706"` (0), `Baril AND Kirgizov AND Vajnovszki` (1,
unrelated Gray-code note 24700702), `"Catalan words" AND "001" AND "012"` (0). Web search (extended) for
descent-preserving bijections on these pairs: only the papers above plus the BMRS length-four paper.

Closest: Baril–Mansour–Ramírez–Shattuck (2026, before 2 Dec), §2, define an auxiliary recursive bijection
g_n between run-free (no two equal adjacent letters) Catalan words avoiding 213 and 312 (1-based = 102 and
201), used to build a 1324/1423 bijection. It is not claimed to preserve descents, is a different map,
and does not address the 2018 question. (Implementing g_n as I read it — π = 1α1β ↦ 1β1g(α) — it is
injective on run-free 213-avoiders but for n ≥ 5 some images contain two equal adjacent letters and
descents are not preserved, e.g. 12121 ↦ 12112; this is a remark about my reading, not part of the entry.)
Classification: **NO-EARLIER-MATCH** for the three explicit descent-preserving bijections. Novelty is
modest for two of them: 001→012 and 101→120 are the bijections read off the source's own functional
equations; 102→201 is the substantive one. This is now said in the proof file.

## 6. Reproducibility

No bundled computation before. Added `checks/check_bijections.py` (standard library only):
`python3 bijections-and-methods/wave-11-g-catalan-2018-descent-bijections/checks/check_bijections.py`
(n ≤ 11, 1.6 s) and with argument `13` (n ≤ 13, 21 s): all 42 lines end in "bijective, des-preserving".
Role: SANITY-ONLY (the proofs are combinatorial). Documented in a new Reproducibility section.

## 7. Changes made

- 383e63c [Wave 11.G] Add statement, prior work and exhaustive bijection check

## 8. Open gaps and coordinator requests

No open gap. Requests:
- `catalog.tsv` scope/credit: "Equidistributions: Baril–Kirgizov–Vajnovszki (Discrete Math. 2018, Thms 4, 7, 8); contribution is the three explicit descent-preserving bijections asked for in their §4. The 001/012 and 101/120 maps are those induced by the source's first-return grammars; the 102/201 map is a new rearrangement. Not in Baril–González–Ramírez (2024), Baril–Ramírez (2023) or Baril–Mansour–Ramírez–Shattuck (2026)."
- Status icon ⬜→⚙️ (exhaustive sanity check bundled).
- Rank 208: two of the three bijections are routine consequences of the source's grammars; the rank should not move up, and a modest move down would be defensible.
