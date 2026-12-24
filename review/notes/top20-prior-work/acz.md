# Novelty audit, bundle `acz`: the Ahlswede-Cai-Zhang constant-union / constant cross-intersection product problem

> **Prior-work read only (12 December 2026).** No proof was read for correctness and no computation was replayed. This file is not a review report and has no row in the ledger. Research drafts were read at public `work-research` commit `20ebe00`; `kiwi-main` in the text means this repository's catalog tree and `solved/` means the comparison collection `1337isnot1337/solved-conjectures`. The verdict words used below (NEW; NEW, CLOSE PRIOR ART; PARTLY KNOWN; KNOWN) are the reader's own scale. The coordinator's mapping to the campaign's `prior_work` classes, and the limits of this pass, are in [README.md](README.md).

Auditor's date: 12 December 2026. This audit covers novelty only. The proofs are assumed correct and were not checked.

## Summary table

| ID | Verdict | Confidence | Closest prior work | One-line reason |
|---|---|---|---|---|
| R011 (lead), `research/early/acz/PROOF.md` (+ `equality.md`) | **PARTLY KNOWN** | medium-high | Alon-Lubetzky, Combinatorica 29 (2009), arXiv math/0608173 (all l >= l0, with equality cases); Keevash-Sudakov, JCTA 113 (2006) (l = 2); Frankl-Rodl 1987 / ACZ 1989 (l = 0, 1) | The bound and the extremizers are already published for t = 0, 1, 2 and for every t >= some unspecified l0. Nothing I found covers the middle range 3 <= t < l0, the exact value C(n,t) for t <= n < 2t-1, or the equality list for small t. Alon-Lubetzky name the full range as an open problem. So "closing the conjecture for all t" appears new. |
| R136 (secondary), `research/early/acz/weighted.md` | **NEW, CLOSE PRIOR ART** | low-medium (light pass) | R011 itself; ACZ 1989 Sections 2 and 6 (general sum-type 4-word inequalities; product measures) | I found no constant *weighted* cross-intersection product theorem. It is a direct extension of R011, which is unpublished, using the same machinery. ACZ's general sum-type framework is the nearest published setting, but it only gives non-sharp bounds. |

## Key findings

1. **The problem statement is accurate, and in one respect broader than the usual citation.** I opened the 1989 scan. On p. 81, Section 4, ACZ state a "Conjecture" (their own word, so it is a genuine conjecture): M*(mu, delta, n) = max_{0<=m<=delta} 2^m C(n-m, delta-m). Here M*(mu, delta, n) is the largest |A||B| over pairs with constant union |a ∪ b| = delta (defined on p. 80, (3.10)-(3.11)). On p. 80 ACZ also note that complementing gives M*(mu, delta, n) = M*(lambda, n-delta, n). With t = n - delta this is exactly R011's displayed formula, for all n. Alon-Lubetzky and Keevash-Sudakov restate only the range n >= 2l. So R011's small-ground-set clause (C(n,t) for t <= n < 2t-1) is part of the original conjecture. That part is not covered by AL's theorem, which is tight only for n >= 2l-1. The repository's description of the source is correct, and so is its page reference.
2. **Named parts are already published** (all OPENED):
   - t = 0, 1: the bound P_0 <= 2^n, P_l <= 2^{n-1} of Frankl-Rodl (reproved by ACZ). AL state that this settles l in {0, 1}.
   - t = 2: Keevash-Sudakov, Theorem 1.2: P_2(n) = 3·2^{n-3} for n >= 3.
   - t >= l0: Alon-Lubetzky, Theorem 1.1. For every n they prove the bound C(2l,l)2^{n-2l} and give the full list of extremal pairs. Their list uses kappa in {2l-1, 2l}, blocks of size 1 or 2, and free coordinates X, Y. R011's `equality.md` list is the same, and the repository says so. l0 is not made explicit.

   The new content is therefore: the explicit range 3 <= t < l0 (in practice "all t" with an explicit threshold 256 plus a rational check for 9..255), the small-n exact value, and the equality classification for small t. AL's concluding remarks ask exactly for "all values of l", and Keevash-Sudakov remark that their method might reach other small l with heavy case analysis. I found no later paper or preprint that does either, up to 12 Dec 2026.
3. **Relation to the older Wave 36.3.** Wave 36.3 is at `kiwi-main/partials/wave-36-3-uniform-cross-intersections-through-twelve/PROOF.md`; there is also a near-identical copy in `kiwi/partials/`. It proves P_t(n) <= C(2t,t)2^{n-2t} for all n and 3 <= t <= 12, with equality for n >= 2t-1. It gives no classification and no small-n exact value. R011 strictly contains Wave 36.3. It reuses Wave 36.3's strict-majority deletion reduction, its three-member analysis and its affine-slice density caps (its bound (1) is introduced as "a compact version of the argument of Wave 36.3"). It then replaces the finite case analysis by an entropy/forcing argument that works for t >= 9, with a hand proof for t >= 256 and a rational check for 9..255. For 3 <= t <= 8 the density caps already suffice. As far as the literature goes, Wave 36.3 and R011 claim overlapping territory and should not both be counted as separate contributions. R011 is the superset.

## R011: product theorem for all t, with equality cases (lead)

### 1. Claim and scope
Let A, B ⊆ 2^[n] with |A ∩ B| = t for all cross pairs. The claim is max |A||B| = max_{0<=m<=n-t} 2^m C(n-m, t). This equals 2^n c_t = C(2t,t)2^{n-2t} for n >= 2t-1, and C(n,t) for t <= n < 2t-1. It holds for every t >= 0 and every n.

`equality.md` lists all maximizers for every t >= 1. They are the singleton-versus-full-level pair for n <= 2t-1, and the Alon-Lubetzky block construction for n >= 2t-1. The proof covers 9 <= t <= 255 by an exact computer check (`check.py`) and t >= 256 by hand. The statement leaves nothing open within the problem.

### 2. Source problem
- R. Ahlswede, N. Cai, Z. Zhang, "A general 4-words inequality with consequences for 2-way communication complexity", Adv. Appl. Math. 10 (1989) 75-94, DOI 10.1016/0196-8858(89)90004-3 (Crossref record retrieved). **OPENED**: scanned PDF at the noah.nrw link given in the repository.
  - p. 80: M*(mu, delta, n) is defined for constant union delta, and the complementation remark is made.
  - p. 81, Section 4: "Conjecture. M*(mu, delta, n) = max_{0<=m<=delta} 2^m C(n-m, delta-m)."
  - pp. 81-83: Theorem 2 (one-sided union <= delta, value sum_{k<=delta} C(n,k)) is a different, solved problem, as PRIOR.md says.
  - p. 83, Section 5: the asymptotic behaviour (it opens with "The asymptotic behaviour of M*(mu, delta, n)").
  - p. 85: Theorem 1' and Theorem 2' with product measures P^n, Q^n.
- Restatements (OPENED): Alon-Lubetzky (intro, p. 2) and Keevash-Sudakov (intro, before Theorem 1.2) both state the conjecture for n >= 2l (KS: n >= 2l-1). Sgall's question of whether P_l(n) decreases in l is described in AL; I did not open Sgall 1999 itself.

### 3. Prior results
| Work | What it proves | Status |
|---|---|---|
| P. Frankl, V. Rodl, "Forbidden intersections", Trans. AMS 300 (1987) 259-286, DOI 10.1090/S0002-9947-1987-0871675-6 | P_0 <= 2^n, P_l <= 2^{n-1} (l >= 1); this settles l = 0, 1 | Metadata retrieved. Content as described by AL (OPENED in AL, p. 2); FR paper itself UNVERIFIED |
| J. Sgall, "Bounds on pairs of families with restricted intersections", Combinatorica 19 (1999) 555-566, DOI 10.1007/s004939970007 | L-cross-intersecting bounds; asks whether P_l(n) decreases with l | Metadata retrieved; content via AL and KS (OPENED there), paper UNVERIFIED |
| P. Keevash, B. Sudakov, "On a restricted cross-intersection problem", JCTA 113 (2006) 1536-1542, DOI 10.1016/j.jcta.2005.10.008 | Theorem 1.2: P_2(n) = 3·2^{n-3} for n >= 3. Concluding remark: the method may handle other small l but needs heavy case analysis for small n | **OPENED** (full PDF) |
| N. Alon, E. Lubetzky, "Uniformly cross intersecting families", Combinatorica 29 (2009) 389-431, DOI 10.1007/s00493-009-2332-6, arXiv math/0608173 | Theorem 1.1: there is an l0 such that for all l >= l0 and all n, P_l(n) <= C(2l,l)2^{n-2l}, with full equality characterization (kappa in {2l-1, 2l}, tau two-element blocks, free sets X, Y). Section 7 asks for all l | **OPENED** (full arXiv PDF text) |
| R. Holzman, J. Korner, "Cancellative pairs of families of sets", Eur. J. Combin. 16 (1995) 263-266, DOI 10.1016/0195-6698(95)90031-4 | A different problem (cancellative pairs). AL do not cite it in this context | Metadata only; no connection to this problem found |
| Later citers of AL (OpenAlex list, 7 items): Sachdeva-Saket 2011; Guruswami-Sachdeva-Saket 2015 (hypergraph vertex cover hardness); Godsil-Meagher book 2015; Girão-Snyder EJC 2019 (arXiv 1706.06994, disjoint pairs avoiding a cross-intersection size); Mathew-Ray-Srivastava, Graphs Combin. 2020 (arXiv 1903.01872, "fractional" c/d-cross-intersecting: |A∩B| = (c/d)|B|); Wang-Hou, Graphs Combin. 2023 (fractional, DOI 10.1007/s00373-023-02674-4) | None proves the constant-l product bound for further l | Abstracts OPENED for Girão-Snyder and Mathew-Ray-Srivastava; others by title only |
| Citers of KS (OpenAlex, 5 items, including a 2026 multicolour Turán preprint, arXiv 2611.40048) and of ACZ 1989 (23 items, mostly communication complexity) | Nothing on P_l for 3 <= l < l0 | Titles; abstract of 2611.40048 OPENED |

**No resolution found.** No paper or preprint I located proves the ACZ conjecture for any l in 3..l0-1, or for all l. None gives an explicit l0, the small-n exact value, or small-l equality cases. The many 2022-2026 arXiv papers on "cross-t-intersecting" families (e.g. 2510.11724, 2503.15971, 2610.38328, 2611.15327) deal with the *at least t* / uniform / Hilton-Milner setting, which is a different problem.

### 4. Method
The reduction (strict-majority deletion) is Keevash-Sudakov's deletion lemma. This is credited both in Wave 36.3 and in PRIOR.md. The linear-algebra framing (orthogonal real spans, affine hulls, exposing groups of variables, Sperner/LYM antichain bounds) follows the Alon-Lubetzky approach. AL use Littlewood-Offord, Sperner extensions and large deviations. The entropy-deficit / forcing-probability bookkeeping and the explicit finite check are R011's own contribution. This is not a routine consequence of known work: AL explicitly left all l open and could not make l0 explicit. But the toolkit is standard for this problem.

### Checks of the repository notes (`research/early/acz/PRIOR.md`, `research/PRIOR-WORK.md`)
- PRIOR.md citations exist and say what the notes claim:
  - ACZ: Section 4, p. 81, delta = union, Theorem 2 one-sided. All confirmed.
  - Keevash-Sudakov: t = 2 and the deletion method. Confirmed.
  - Alon-Lubetzky: Theorem 1.1, sufficiently large l, no numerical threshold, equality classification. Confirmed.
- Omissions in PRIOR.md:
  - Frankl-Rodl (who settled t = 0, 1 via the 2^{n-1} bound) and Sgall's monotonicity question are not mentioned. The case t = 1 is attributed only to the repository's own "Wave 34.5".
  - PRIOR.md does not say that the small-n clause belongs to ACZ's original conjecture. AL's form covers only n >= 2l, so the small-n clause is a genuinely uncovered part.
- `research/PRIOR-WORK.md` has **no row** for this result. The topic appears only in `research/README.md` (line 371) and `PLACEMENTS.md` (row 1: "Ahlswede-Cai-Zhang constant union conjecture ... Extends Wave 36.3").
- Wave 36.3 header (kiwi-main) labels the target "Self-posed" and the source year 2006, linking AL. This is a mis-attribution: the problem is ACZ's 1989 conjecture, as the Wave 36.3 body itself says.
- The PROOF.md phrase "as stated by Alon and Lubetzky" is fine. Note, though, that AL's restatement (n >= 2l) is narrower than ACZ's.
- Competing collection (`repos/solved`): I grepped for Ahlswede, Lubetzky, "uniformly cross", "cross-intersecting", "constant union", Sgall and "4-words". There are no hits on this problem, so no overlap. Its "Blázsik-Lemons one-intersection" and "Gyárfás one-intersection" entries are unrelated.

### Searches run
- arXiv API:
  - `all:"cross intersecting" AND all:Lubetzky`
  - `abs:"l-cross-intersecting"`
  - `abs:"cross-intersecting" AND abs:"product" AND abs:"intersection"` (40 newest, through Dec 2026)
  - `all:Ahlswede AND Cai AND Zhang`
  - `abs:"uniformly cross"`
  - `abs:"exactly" AND abs:"cross-intersecting"`
  - abstracts fetched for 2610.38328, 2605.04799, 2608.17219, 2610.32499, 1509.02249, 1903.01872, 1706.06994, 2411.13510, 2611.40048
- Crossref: bibliographic lookups for the six classical papers.
- OpenAlex `cites:` lists for AL, KS, ACZ 1989 and Sgall 1999.
- WebSearch (extended) for the ACZ conjecture "all l", for small l / l = 3, and for the binomial formula with "cross-intersecting" 2025-2026.
- zbMATH API probe (no usable result).
- Not done: Google Scholar; full-text search of 2025-2026 theses; MathOverflow (PRIOR.md reports one). OpenAlex citation coverage is incomplete, since only 7 citers of AL are indexed. A negative search is not proof of novelty.

## R136: weighted constant cross-intersections (secondary, light pass)

1. **Claim.** Take positive real element weights w_i and an attainable T > 0. Let t be the minimum cardinality of a set of weight T. If w(A ∩ B) = T for all cross pairs, then |A||B| <= max_{t<=j<=n} 2^{n-j} C(j,t), which is sharp. The file also gives an equality classification: R011's list with all active weights equal to T/t, except for n = t.
2. **Source.** It is self-posed as an extension of R011. The file notes that ACZ Section 6 treats product measures on the families, not element weights. I confirmed on p. 85 of the scan (Theorem 1', Theorem 2', with product measures P^n, Q^n) that ACZ Section 6 is about measures on the families. ACZ's general framework (Section 2: sum-type functions f_n = sum f(x_t, y_t) with an R-4-words property) contains constant weighted intersection as a special case when the weights are equal. With unequal weights it is not literally sum-type, since there is a different f per coordinate. In any case it only yields bounds of the form M(f,R,1)^n, which are not sharp here.
3. **Prior results.** No paper found on constant weighted cross-intersection product bounds. The fractional cross-intersecting papers (Mathew-Ray-Srivastava 2020; Wang-Hou 2023) prescribe |A ∩ B| as a fraction of |B|, which is a different condition. Tompkins' arXiv 2605.04799 (an intersection-weighted EKR theorem) weights family members, not elements, and is unrelated. Searches: the arXiv queries above plus the citer lists; no dedicated search beyond that (light pass).
4. **Method.** The method is the R011 machinery carried over with the inner product <x,y>_w. Novelty depends on R011, which is itself unpublished.

**Verdict:** NEW, CLOSE PRIOR ART. Confidence low-medium, because only a light search was done.

## Limits of this check
- The ACZ scan was read visually at low resolution, pp. 76, 80, 81, 83, 85 and 90. I did not read ACZ Section 5 in full, so I could not rule out that ACZ settle small cases (e.g. small delta) there.
- Sgall 1999, Frankl-Rodl 1987 and Holzman-Korner 1995 were not opened. Their content is taken from AL and KS.
- Citation indexes are incomplete. Very recent preprints (Nov-Dec 2026) not indexed by arXiv keyword search could be missed.
