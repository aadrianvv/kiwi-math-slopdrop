---
id: Wave 41.3
rank: 132
path: results/graphs-and-algorithms/wave-41-3-sparse-general-monophonic-position/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — refutes the extremality conjecture before Tuite–Thomas–Chandran Thm 3.8; unicyclic gp bound is Yao–He–Ji 2022; the supporting minimum-order companion is the source's own Thm 2.7 / Cor. 2.9
replay: PASS
computation_role: MIXED
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: E(n;a,a+1)=n and E(n;a,a+3)=n+1 for a ≥ 3 are correct and refute the conjectured extremality of the Theorem 3.8 constructions; the unicyclic gp bound and pendant extension are now credited, and the supporting minimum-order theorem turns out to be contained in the same source's Corollary 2.9.
---

## 1. Statement reviewed

$E(n;a,b)$ = least number of edges of a connected order-$n$ graph with mp $=a$, gp $=b$ (the source's $\mathrm{ex}^-(n;a;b)$). Claim, for every $a\ge3$: $E(n;a,a+1)=n$ for $n\ge a+4$; $E(n;a,a+3)=n+1$ for $n\ge a+9$; no unicyclic graph with $(a,a+1)$ has order $<a+4$.

Source: Tuite–Thomas–Chandran, arXiv:2106.06827v3 and Ars Math. Contemp. 25 (2025) #P1.09 (both opened; published text and numbering agree). §3: "For other values of a and b we conjecture that the following construction is extremal", then Theorem 3.8 (opposite parity: $\mathrm{ex}^-\le n+\frac{b-a+3}{2}$ for $n\ge\frac{5b-3a+11}{2}$). For $b=a+1$ this proposes $n+2$ from $n\ge a+8$; for $b=a+3$, $n+3$ from $n\ge a+13$. The entry's ranges contain these, so the conjecture fails in both families. The entry's description ("proposed extremality … before Theorem 3.8") is accurate; a precise quotation was added.

Lean (`formalization/KiwiLean/Wave41_3.lean`, statements read): `witness : connected ∧ size = 11 ∧ mp = 3 ∧ gp = 4` for the pentagon with a 5-edge pendant path at 0 and a leaf at 1, and `beats_proposed_size : … 5*gp-3*mp+11 ≤ 2*11 ∧ size < 11+(gp-mp+3)/2`, i.e. the instance $a=3$, $n=11$ lies in the conjectured range and beats $n+2$. mp/gp are computed from all simple paths filtered to chordless resp. shortest ones. This refutes the conjecture at one point; the two infinite formulas and the lower bounds are not in Lean — badge and SCOPES text accurate.

## 2. Correctness

Read in full (non-Lean part): gap-one construction — mp $=L+1$ (every cycle triple lies on an induced path; with a leaf at root $r$ the only cycle pair not on an induced path from $r$ is $N_C(r)$, and $N_C(0)\ne N_C(1)$; attainment by all leaves plus vertex 2, using that leaf-to-leaf induced paths use edge 01) and gp $=L+2$ (direction argument; witnesses $\{$leaves$,2,4\}$, distances rechecked); tree lower bound $E\ge n$; minimal unicyclic order (C3/C4 have only geodesic induced paths, so cycle length $\ge5$; gp $\le\max(3,n-3)$). Gap three: the unicyclic bound gp $\le\max(3,L+2)$ via the antichain argument and the one-tree case (leaf count plus the root), mp $\ge L$, hence gp $-$ mp $\le2$; the theta base by replay; leaf duplication (both directions); pendant lengthening (consistent with source Lemma 2.8). No error found. The supporting companion was read for its claim and compared with the source (see §5), not line by line.

## 3. Edge cases and hypotheses

$a\ge3$ throughout ($a=2$, $b=3$: cycles, $E=n$, in the source). In gap one, $L=a-1\ge2$, so the bound $\max(3,L+2)=L+2$. Even cycles: antipode assigned to either direction, handled. Duplication keeps $t\ge0$, giving all $a\ge3$ at $n=a+9$.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Tuite–Thomas–Chandran, arXiv:2106.06827v3; AMC 25 (2025) #P1.09 | the conjecture; Thm 1.1 (trees); Lemma 2.8; Thm 2.7/Cor 2.9 (companion) | opened and read (§2 in full, §3 text before and proof of Thm 3.8); published p. 7 rendered to confirm the range "b/2 ≤ a" |
| Thomas–Chandran–Tuite–Di Stefano, DAM 354 (2024) 72–82, arXiv:2012.10330 | unicyclic mp, pendant lemma, realization (cited by entry) | as described in the survey arXiv:2501.19385 and the source; not re-opened |
| Yao–He–Ji, Open Math. 20 (2022) 1021–1029 (added) | unicyclic gp bound (k=1 case) | abstract (OpenAlex) and exact statement as summarised in arXiv:2611.29136 §1; full text not downloadable (publisher refused) |
| Klavžar–Tan–Tuite et al., *The general position problem: a survey*, arXiv:2501.19385v5 | prior-work screen | opened; §4.1 reports ex⁻ as "n(G)+O(1), but not known exactly" |

## 5. Prior work

arXiv API: `abs:"monophonic position"` and `all:"monophonic position"` (4 each: 2012.10330, 2106.06827, 2306.09965 lower gp sets, 2412.09837 products), `abs:"general position number" AND abs:size` (10; incl. 2611.29136 cacti, 2612.00421 random graphs — none on ex⁻), `abs:"general position" AND abs:survey` (2501.19385). Semantic Scholar citations of 2106.06827 (14): products, colourings with position sets, polynomials, mutual-visibility, algorithms — none on minimum size. Zenodo API: `"monophonic position"` (3: Newton 25046632, created 2026-12-10 10:35 UTC, on monophonic-position *colourings* — different conjecture; Graham 23915321 on colourings; Yan 21995203, created 2026-08-18 12:15 UTC, on the same source's circulant Conjecture 4.5 — not this theorem), `"general position number" monophonic`, `2106.06827`, `"3094.bc6"`, `monophonic general position minimum size unicyclic`, `Tuite Thomas Chandran extremal position` (nothing relevant). Local He corpus: several general-position notes (Steiner, polynomials, random graphs, Mycielski, Fibonacci cubes), none on mp/gp minimum size.

Classification for the ranked theorem: NO-EARLIER-MATCH. Credits added: Yao–He–Ji's cactus bound contains the unicyclic gp bound; the pendant extension is the source's Lemma 2.8.

**Companion (supporting file):** its theorem ("for $2\le a<b\le3a/2$ a connected graph with (mp,gp)=(a,b) and order n exists iff n ≥ b+2") is contained in the source's own Theorem 2.7 / Corollary 2.9, which prove it for $3\le a<b\le2a$ (published p. 7: "For 3 ≤ a < b and b/2 ≤ a … if and only if n ≥ b + 2"), with the same lower bound (Lemma 2.6) and an essentially identical two-hub construction (Mas(r,s), Lemma 2.5). The companion's own text says the source paper's realization proof "uses half-wheels and does not provide the two-spare-vertex formula" — that refers to the older paper 2012.10330 and misses this one. A note was added to the supporting file. The entry's remark that Conjecture 4.5 was "refuted on MathDB and fully classified in Cinna Davis's repository" could not be checked (github.com not reachable from this environment); it does not bear on this theorem.

## 6. Reproducibility

`python3 checks/sparse-position-replay.py` → exit 0, 0.02 s, 12 lines; last line `n=14 e=45 (mp,gp)=(8, 12); …` (matches baseline). Code read: exhaustive over all $(k+1)$-subsets with exact induced-path and geodesic-triple families. Theorem-critical for the theta base (mp 3, gp 6); sanity for the gap-one bases ($a\le7$) and the companion bases. Replay section added.

## 7. Changes made

- 2f38960 [Wave 41.3] Credit Yao-He-Ji and source Lemma 2.8; mark the companion as the source's Cor. 2.9

## 8. Open gaps and coordinator requests

No mathematical gap. Requests:
- `catalog.tsv` scope/credit column: "Refutes the extremality conjectured before Tuite–Thomas–Chandran (AMC 2025) Thm 3.8: E(n;a,a+1)=n for n ≥ a+4 and E(n;a,a+3)=n+1 for n ≥ a+9, all a ≥ 3 (one instance in Lean). Unicyclic gp bound from Yao–He–Ji (Open Math. 2022); pendant extension is the source's Lemma 2.8. The supporting minimum-order theorem is the source's own Thm 2.7 / Cor. 2.9."
- The supporting companion adds nothing beyond the source's Corollary 2.9 (which covers a larger range); it should not be credited anywhere as new. Rank 132 for the main theorem looks reasonable.
