---
id: Wave 10.2
rank: 103
path: bijections-and-methods/wave-10-2-gessel-strong-digraph-cycle-bijection/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — identity is Archer–Gessel–Graves–Liang (2020) eq. (16); construction = Garsia–Milne involution principle on two classical cancellations (Moon–Moser condensation, Robinson source-component marking)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The involution-principle bijection between strong digraphs and cycles of decorated strong tournaments is correct and answers the bijection request of Archer–Gessel–Graves–Liang in the unweighted case; the source location was wrong ("Cor. 13") and the classical ingredients (Garsia–Milne, Robinson, de Panafieu–Dovgal) were uncredited — fixed.
---

## 1. Statement reviewed

For every finite nonempty linearly ordered label set V, an explicit label-preserving bijection
between strong loopless digraphs on V (2-cycles allowed) and cyclic arrangements (up to rotation)
of blocks partitioning V, each block carrying a strong tournament and one free bit per internal
unordered pair. Counting: Σ s_n xⁿ/n! = −log(1 − Σ 2^{C(n,2)} t_n xⁿ/n!), Archer–Gessel–Graves–
Liang (AGGL), arXiv:1909.01550 v3 = Discrete Math. 343 (2020) 112041, eq. (16), §3. AGGL, after
eq. (18) (p. 14–15): "we might hope that (16) and (18) could be explained combinatorially by a
bijection from strong digraphs to cycles of strong tournaments with some additional structure.
But we have not been able to find such a bijection." Gessel, ECA 2:2 (2022) Interview #S3I8,
question (2), repeats the request for (16). The entry answers (16) only and says so; (18) is not
claimed. The header cited "after Cor. 13": there is no Corollary 13 in v1, v2 or v3 (Proposition
13 is about trees); corrected to "§3 after eq. (18)".

## 2. Correctness

Read in full: the signed calculus (alternating paths between fixed sets of two sign-reversing
involutions; parity bookkeeping; composition by gluing identity matchings — this is Garsia–Milne),
the encoding D ↔ decorated tournaments (bit (i→j) gives orientation, (j→i) decoration; independent
per pair), D = SEQ⋆(T) via the condensation of a tournament, the left involution on (1−T)⋆D
(prepend/strip the first strong component; fixed points: both factors empty), the right
involution on D⋆K (⋆ bits read as arcs from marked components to unmarked vertices; marked
components are exactly a subset of source strong components; toggling the source component with
least label preserves the underlying digraph and its set of source components, fixed point: empty
digraph). Pointing step K^• = −S^•K, (1−T)^• = −T^•, S^•(1−T) ≃ T^•, multiplication by SEQ(T) and
the cancellation (1−T)SEQ(T) ≃ 1, giving S^• ≃ T^•SEQ(T), and the reading of the right side as a
cycle rooted at the block of the distinguished (least) label. All steps hold; bits to untouched
factors are carried unchanged because each involution preserves the union of the vertex sets it
acts on. Recomputed n = 2 (1 = 1) and n = 3 (16 + 2 = 18).

## 3. Edge cases and hypotheses

n = 1 (single vertex strong, one block); n = 2 (only the 2-cycle digraph; one cyclic order of two
singletons; no strong 2-tournament); empty label set excluded and handled separately (stated).
Orientation convention of a "cycle up to rotation, not reversal" matches −log(1−T).

## 4. Cited results

| Citation | Used for | Verified |
|---|---|---|
| AGGL, arXiv:1909.01550 v3 / Discrete Math. 343 (2020) 112041 | identity (16), request after (18); proof of Thm 6 (source-component marking with β = −1) | opened, §3 read; v1, v2 checked for "Corollary 13" (absent) |
| Gessel interview, ECA 2:2 (2022) #S3I8 | request (2) | opened, p. 3 question (2) read |
| Moon–Moser, Canad. Math. Bull. 5 (1962) | tournament condensation recurrence | via AGGL (not opened) |
| Robinson 1973 / 1995 | marking source components | via AGGL and de Panafieu–Dovgal (not opened) |
| de Panafieu–Dovgal, arXiv:1903.09454, Acta Math. Univ. Comenian. 88 (2019) 989–996 | (added) arrow product, marked source-like components | opened, §§2–3 read |
| Garsia–Milne, PNAS 78 (1981) 2026–2028; JCTA 31 (1981) 289–339 | (added) involution principle | metadata via Crossref |
| Ostroff, PhD thesis, Brandeis 2013 | (added) closest sign-reversing-involution work | opened (PDF), searched; no such correspondence |

## 5. Prior work

Queries: arXiv API `abs:"strong digraphs" AND abs:"strong tournaments"`, `abs:"strongly connected
digraphs" AND abs:tournaments AND abs:bijecti*`, `all:"strong digraphs" AND all:combinatorial AND
all:Gessel`, `abs:"strong digraphs" AND abs:bijection`, `abs:"strongly connected" AND
abs:digraphs AND abs:"combinatorial proof"` (by date, to Dec 2026); web search for a combinatorial
proof/bijection of the strong digraph / strong tournament cycle formula; MO search "strong
digraphs tournaments"; Zenodo `"strong digraphs" tournaments`, `"strong tournaments" bijection`;
arXiv author search de Panafieu–Dovgal. No bijection found; the 2026 hits (Bernardi–Fang
arXiv:2605.16028 on subgraph/orientation equidistributions; Ghazal arXiv:2611.41216) are unrelated.
Both involutions are the classical cancellation proofs made explicit and the bijection is their
Garsia–Milne composition; these are now credited. Classification NO-EARLIER-MATCH for the
explicit bijection, which is an involution-principle bijection (algorithmic, not a direct
structural description; the title says so).

## 6. Reproducibility

No computation in the proof (SANITY-ONLY). Ran from the entry folder: `replay_strong_digraph_cycles.py`
exit 0, 3.6 s, `5 565080 565080`; `replay_strong_digraph_bijection.py` exit 0, 0.85 s (exhaustive
injectivity + round trip n ≤ 4, 64 random round trips each n = 5..8);
`replay_strong_digraph_weighted_bijection.py` exit 0, 0.5 s. Code of the bijection replay read: it
implements the left/right involutions and the alternating paths of the proof. The weighted script
uses the opposite pair encoding and asserts that ascents − descents is preserved — this would
bear on AGGL (18), but the proof does not claim or prove it; recorded as an unproved observation.
Added a Reproducibility section with commands and expected output.

## 7. Changes made

- decee87 [Wave 10.2] Fix source location and credit the classical ingredients
- (this commit) [Wave 10.2] Add review report

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv`: source label "Archer–Gessel–Graves–Liang, after Cor. 13" → "Archer–Gessel–Graves–Liang, §3 after eq. (18)"; scope/credit text: "Give a combinatorial explanation of the strong-digraph/strong-tournament cycle identity (AGGL eq. (16)). — An explicit Garsia–Milne involution-principle bijection, composing the classical tournament-condensation and source-component (Robinson; de Panafieu–Dovgal) cancellations; unweighted case only, descent refinement (18) not treated." (replace "direct positive correspondence", which overstates).
- Same source-label fix in `RANKING.md` / README rows if they carry "after Cor. 13".
- Rank 103: reasonable; an involution-principle answer to a named request is modest but real.
- Possible follow-up (not claimed): the weighted script suggests the bijection with the opposite encoding also explains (18).
