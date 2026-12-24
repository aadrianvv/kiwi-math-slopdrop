---
id: Wave 56.1
rank: 243
path: results/enumerative-combinatorics/wave-56-1-four-records-on-alternating-permutations/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — HKZ Thm 5.2 gives the two pair marginals; Zenodo 10.5281/zenodo.25066846 (created 2026-12-10 18:46 UTC) is a later record
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: A polynomial-time transfer over words with guessed suffix extrema, followed by an n-th finite difference, computes the joint distribution of the four strict record statistics over permutations with any prescribed up–down signature; the argument is correct and an independent replay (all signatures to n = 8) is now bundled.
---

## 1. Statement reviewed

For σ ∈ {<,>}^{n−1}, F_σ(z₁,…,z₄) = Σ over permutations of [n] with signature σ of
z₁^{lrmin} z₂^{lrmax} z₃^{rlmin} z₄^{rlmax} (strict records). Claim: with P_σ(q; z) the analogous
enumerator over words on [q] with strict adjacent comparisons, P_σ(q) is computed by the stated
transfer with O(q⁵) states per boundary and O(q) transitions per state, and
F_σ = Σ_j (−1)^{n−j} C(n,j) P_σ(j); hence F_σ is computable in O(n⁸) arithmetic operations for numeric
weights and O(n¹²) for the full polynomial.

Source: Han–Kitaev–Zhang, JCTA 213 (2025) 106034, arXiv:2408.12865 (v2 read), §7: "one could generalize
our results on the joint distribution of alternating permutations in Theorem 5.2 by exploring the
simultaneous control of three or four maxima/minima statistics, akin to the approach in [5] for
separable permutations". This is an open-ended research direction; [5] (Chen–Kitaev–Zhang) works with
generating functions. The entry gives an exact polynomial-time algorithm, not a generating function, and
says so ("does not claim elementary closed forms"). That is a legitimate answer to "simultaneous
control", but weaker than the generating-function type the source points to. The catalog/ranking blurb
("exact simultaneous distribution … via polynomial-time rank-compression transfer") is accurate but
does not say the answer is algorithmic; a clarified wording is proposed in §8. No Lean badge.

## 2. Correctness

Read in full. Transfer: on an accepted path the guessed suffix pairs are forced backwards from E by
B = C ⊔ x, so they equal the true suffix extrema; prefix pairs are correct forwards; the four indicators
are exactly the strict record tests ✓. Packed-word decomposition: adjacent strict comparisons and strict
records are invariant under increasing injections ✓, so P_σ(q) = Σ_k C(q,k) A_{σ,k} with A_{σ,n} = F_σ
and A_{σ,k} = 0 for k > n; the n-th forward difference at 0 of C(q,k) is [k = n] ✓. Complexity: per q,
n boundaries × O(q⁵) states × O(q) transitions; summing q ≤ n gives O(n⁸) ✓; times O(n⁴) monomials for
the full polynomial ✓.

Recomputation: I implemented the transfer and the formula literally (polynomials as exponent
dictionaries, exact integers) and compared with brute force: word transfer = direct word enumeration
for all signatures with n ≤ 5, q ≤ 4; F_σ = brute force for all 255 signatures with n ≤ 8 and both
alternating signatures at n = 9. All agree.

## 3. Edge cases and hypotheses

n = 1 (empty signature, weight z₁z₂z₃z₄) and the empty word convention are covered by the check.
Repeated letters at non-adjacent positions are allowed in P_σ and handled by strict comparisons; the
check tests this directly.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Han–Kitaev–Zhang, JCTA 213 (2025) 106034, arXiv:2408.12865 | the question (§7) | arXiv v2 opened; §7 and §1.3 read; journal ref and DOI confirmed via arXiv API |
| Chen–Kitaev–Zhang, DAM 355 (2024) (source's [5]) | context (added to credit) | reference list of the source only |

## 5. Prior work

- Coordinator-named candidate: Z. He, "Four record statistics in alternating permutations and
  flat-pattern avoiders", Zenodo 10.5281/zenodo.25066846, **created 2026-12-10 18:46:59 UTC** (version
  1.0, concept 25066845), i.e. after the public release (07:26 UTC). PDF opened and read. Its Theorem 1
  gives a transfer (Françon–Viennot gap histories, at most four states per gap count) for the same
  four-variable distribution on up–down and down–up permutations; its Theorem 2 extends it to the four
  flat-POP families of HKZ Figure 2 with rational generating functions. It does not treat general
  signatures; the entry does not treat POP avoiders. As a later record it does not change the
  classification; it is cited in the proof file as such.
- Zenodo (sort=newest): "2408.12865" (0); alternating AND permutations AND records AND "four" (10;
  the record above and unrelated ones, incl. 25066098 "Complementary Springer statistics…", created
  2026-12-10 18:27 UTC, a different HKZ question); "left-to-right maxima" AND alternating AND joint (2,
  same two); Han AND Kitaev AND Zhang AND alternating (1, the record above); "descent set" AND records
  AND … (0); Springer AND "flat POPs" (0).
- Web search (1 query on the joint distribution of four record statistics on alternating permutations):
  only HKZ, Chen–Kitaev–Zhang (separable permutations) and related pattern papers; nothing on the
  four-record distribution on alternating permutations. The arXiv API was rate-limited during this
  review, so no arXiv listing search by date was completed for this entry.

Classification NO-EARLIER-MATCH (negative search result; the method is a routine transfer-matrix /
finite-difference technique, credited as standard).

## 6. Reproducibility

The proof's Verification section described "a separate replay" that was not in the repository. I added
`checks/check_four_records.py` (independent implementation, Python 3 standard library) and rewrote that
paragraph to describe it. Runs from the entry directory:
- `python3 checks/check_four_records.py` — exit 0, 1.3 s, last line `all checks passed`.
- `python3 checks/check_four_records.py 8 9` — exit 0, 25.7 s, same.
SANITY-ONLY: the proof does not depend on it.

## 7. Changes made

- bab15db [Wave 56.1] Bundle the replay the proof describes; add prior-work section

## 8. Open gaps and coordinator requests

- Status icon ⬜→⚙️ (a check is now bundled); review/computation-roles.tsv: SANITY-ONLY (⚙️).
- `catalog.tsv` scope column, proposed: "Han–Kitaev–Zhang §7: polynomial-time transfer and finite-difference algorithm for the joint distribution of all four records on permutations with any up–down signature, alternating ones included; no generating function."
- `catalog.tsv` credit column (currently empty): "Question and pair marginals: Han–Kitaev–Zhang, JCTA 213 (2025), Thm 5.2. A later record (Z. He, Zenodo 10.5281/zenodo.25066846, created 2026-12-10 18:46 UTC, after the release) gives another transfer for alternating permutations and extends it to flat-POP avoiders."
- review/ZENODO-OVERLAPS.md row for Wave 56.1 is after the release: no "Independent overlapping work" notice should be added.
- Rank 243 is about right; if anything high, since the answer is an algorithm of standard type rather than the generating-function answer the source has in mind.
