---
id: Wave 40.3
rank: 98
path: self-posed/wave-40-3-circulants-arithmetic-pair-chromatic/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — completes, for the family {a,2a,b}, Barajas–Serra (2009, n ≥ 4bc), cycle powers (Prowse–Woodall 2003) and Ahmed et al. (2026) non-unit bounds
replay: ADDED-PASS
computation_role: MIXED
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The classification of χ(C_n(a,2a,b)) is correct (all cases read, the finite n<80 test bundled and passing, formula agrees with brute force for all n ≤ 22); known special cases are now credited and the theorem-critical computation is no longer inline-only.
---

## 1. Statement reviewed

For the circulant on Z_n with jumps ±a, ±2a, ±b (a of order ≥ 3, b ≢ 0; coincident jumps
merge), reduced by gcd(n,a,b), with g = gcd(n,a), m = n/g: if g ≥ 2, χ = 3 if 3 | m, 5 if m = 5,
else 4; if g = 1, with k = min(r, n−r), r ≡ b a^{-1}: k ∈ {1,2} → square-cycle values; k = 3 →
⌈n/⌊n/4⌋⌉; k ≥ 4 → 3 iff 3 | n and 3 ∤ k, 5 for (10,4), (13,4), (13,6), (17,6), else 4.
Self-posed; the linked TheoremDB P5822 (C(1291; 1,10,20), opened: listed as "Open") is a single
instance, correctly declared already implied by Barajas–Serra and not claimed. The header had no
scope/credit line; added.

## 2. Correctness

No Lean. Read in full:
- Arc lemma (same color ⇒ circular distance < n/q; admissible jump ⇒ ≥ n/q). Lower bounds:
  square cycle forces period 3; K_4 at m = 4, K_5 at m = 5.
- g ≥ 2: coset coordinates jb + ua are a bijection (gcd(b,g) = 1), the wrap shift h exists (gb
  ∈ gZ_n), δ's in {1,2} with prescribed sum mod 3 exist for g ≥ 2; four colors via s ∈ [m/4, 3m/8]
  (checked m = 4, 7, ≥ 8), the lifts t_0 + im give b-products forming a coset of mZ_n (spacing
  m ≤ n/2), so the closed half-arc contains one; m = 5 with q = 5 (arc 3n/5 ≥ m since g ≥ 2).
- g = 1: three colors iff 3 | n, 3 ∤ k; k = 3 block coloring and α ≤ ⌊n/4⌋ (checks n = 6, 7 give
  K_6, K_7 correctly); k = 4, n ≥ 80: t = ⌈5n/16⌉ ∈ [A,B] and 4t − n ∈ [n/4, n/4 + 4); k ≥ 5,
  n ≥ 80: step k ≤ n/2 cannot jump a closed interval of length n/2, span k(B − A) > k(n/8 − 2)
  ≥ n/2. Correct.
- Exceptions: five-color multipliers t = 2, 4, 3, 4 checked by hand and by script; independence
  bounds (gap arguments for (10,4), (13,6), (17,6); (13,4) ≅ (13,6) by doubling) checked.
No issue found.

## 3. Edge cases and hypotheses

n = 3, 4, 5 (K_3, K_4, K_5), order-3 a (2a ≡ −a), b ≡ ±a or ±2a (k ∈ {1,2}), b = n/2, and jump
sets with two arithmetic-pair representations (e.g. {1,2,4} mod 10 read with a = 1 or a = 2) are
all consistent; confirmed by the brute-force comparison over all n ≤ 22.

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| Barajas–Serra, Discrete Math. 309 (2009) 5687–5696, doi:10.1016/j.disc.2008.04.041 | method (regular colorings); fixed-set result for n ≥ 4bc; P5822 implied | abstract only (Semantic Scholar; full text not accessible here); bibliographic data via Crossref; theorem number "6(iii)" not checked |
| Heuberger, Discrete Math. 268 (2003) 153–169 | two-jump formula | Crossref metadata only |
| Meszka–Nedela–Rosa, Discrete Math. 308 (2008) 6269–6284 | n/2-jump case | Crossref metadata only |
| Ahmed et al., arXiv:2607.23841 (2026) | Thm 1.1 (non-unit upper bounds), Ex. 2.3 | opened; Thm 1.1 and Ex. 2.2–2.3 read; the entry's description is accurate |
| (added) Prowse–Woodall, Graphs Combin. 19 (2003) 137–144 | chromatic number of cycle powers (k = 1, 2, 3) | Crossref metadata only; credited as "classical, see" |
| TheoremDB P5822 | instance excluded | opened |

## 5. Prior work

Queries: arXiv API `abs:circulant AND abs:"chromatic number"`, `abs:"circulant graphs" AND
abs:"three generators"`, `abs:"distance graph" AND abs:"chromatic number" AND abs:"three"`,
`all:"indispensable" AND abs:circulant`; Crossref for Barajas–Serra, Heuberger, Meszka–Nedela–Rosa,
Prowse–Woodall, Nicoloso–Pietropaoli (DAM 229 (2017), 3-chromatic circulants; title-level only);
Semantic Scholar abstract of Barajas–Serra. The family's subcases are covered by the works
above; no all-orders classification of C_n(a,2a,b) was found. NEW-EXTENSION: what is added is the
unrestricted range (n < 8k for unit pairs, arbitrary extra jump for non-unit pairs) and the
exception list.

## 6. Reproducibility

The proof relies on a finite test for 8 ≤ n < 80 that was only printed inline. Added
`checks/check_arithmetic_pair_circulants.py`: part 1 runs that test verbatim and verifies the four
five-color multipliers (THEOREM-CRITICAL); part 2 compares the formula with exact chromatic
numbers by backtracking (SANITY-ONLY). Runs: default (n ≤ 18) exit 0, 0.8 s, 1704 triples; with
argument 22, exit 0, 78 s, 3190 triples. computation_role MIXED. Documented in a Reproducibility
section.

## 7. Changes made

- 966a841 [Wave 40.3] Bundle the finite multiplier test and a brute-force formula check
- 38f8632 [Wave 40.3] Add scope/credit line, prior-work section and replay notes
- 1af35e3 [Wave 40.3] Soften the cycle-power attribution wording
- (this commit) [Wave 40.3] Add review report

## 8. Open gaps and coordinator requests

No gaps. Requests:
- Status: the entry's header still says "⬜ Pure proof", but the proof depends on a finite
  computation (now bundled). Suggest 🖥️ (computer-assisted) rather than ⚙️ in the shared
  indexes; `computation-roles.tsv` row: theorem-critical (from this report).
- `catalog.tsv` credit column (currently empty): "Special cases known: cycle powers (Prowse–Woodall
  2003; Heuberger 2003), fixed jump sets for n ≥ 4bc (Barajas–Serra 2009, whose regular colorings
  are used), n/2-jump (Meszka–Nedela–Rosa 2008), non-unit upper bounds (Ahmed et al. 2026). New:
  exact value for all orders, with exceptions (10,4), (13,4), (13,6), (17,6); finite check for
  8 ≤ n < 80."
- Rank 98 fine.
