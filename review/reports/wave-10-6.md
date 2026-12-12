---
id: Wave 10.6
rank: 210
path: bijections-and-methods/wave-10-6-unique-disjointness-noninductive/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — bound is Kaibel–Weltge 2013 (inductive; their induction also covers the distance-one hypothesis); new: the requested noninductive proof and linear independence of the subcube indicators
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The first-derivative tensor-Gram proof that subcubes with no two at distance exactly one have linearly independent indicators (hence at most 2^n, answering Thomassé's Barbados 2016 problem 26 without induction) is correct; source link and a misattributed citation (Girão–Snyder, not Frankl–Kupavskii) fixed; prior work made precise.
---

## 1. Statement reviewed

Theorem: a family of distinct faces of $\{0,1\}^n$ (words in $\{*,+,-\}^n$), no two at Hamming distance exactly one, has linearly independent indicator functions; hence at most $2^n$ members. With face$(A,B)$ = ($A$ fixed to 1, $B$ fixed to 0), the distance is $|A\cap B'|+|A'\cap B|$, so $2^n+1$ distinct disjoint pairs contain $i\ne j$ with $|A_i\cap B_j|+|A_j\cap B_i|=1$, in particular $|A_i\cap B_j|=1$. Source: Barbados 2016 open problem list (opened; Thomassé's problem is item 26 of the top-level list): "Given $2^n+1$ pairs … can you prove without using induction that ∃ i, j: |A_i ∩ B_j| = 1?" The entry answers exactly this (distinctness is implicit and necessary, as it notes) and adds linear independence. The header's *Target / Source* linked Kaibel–Weltge's arXiv paper instead of the problem list; corrected.

## 2. Correctness

Read in full. Inner products of the coordinate vectors: $\langle v_\pm(t),v_\pm(t)\rangle=1+t$, $\langle v_+,v_-\rangle=1-t$, with $*$ always 1; at $t=1$, $\langle v_+,v_-\rangle=0$. In $g(t_i)=\|\sum c_FV_F\|^2$ (minimum 0 at $t_i=1$, so $g'(1)=0$), the negative terms come from opposite signs at $i$. They vanish unless the two faces agree with no opposite signs elsewhere, which would mean distance exactly one, excluded. So $g'(1)$ is a sum of two squares, and $P_{(i,\pm)}$, hence $P_{(i,*)}$, preserve the kernel. The product of commuting diagonal projectors isolates $c_F$. The change of basis $(1,1)\mapsto\delta_1$, $(1,-1)\mapsto\delta_0$ sends $(1,0)$ to half the constant function. Checked each step; correct. No induction is used: the argument is the same for each coordinate. Equality case: the $2^n$ faces through a fixed vertex are pairwise at distance 0. Hall/SDR remark: correct.

## 3. Edge cases and hypotheses

$n=0$ trivial. Duplicates are excluded (necessary). The weaker hypothesis allows pairs with both cross intersections of size one; noted in the text.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| Barbados 2016 problem list, #26 | source | opened (HTML), item counted |
| Kaibel–Weltge, arXiv:1307.3543, DCG 53 (2015) | the prior inequality | abstract and journal ref (arXiv API); lemma and inductive proof read in Jukna's write-up (web.vu.lt comment13) and in Fawzi–Parrilo §2.2 |
| arXiv:1706.06994 | "more general intersection bound using induction" | **misattributed** as Frankl–Kupavskii; it is Girão–Snyder, *Disjoint pairs in set systems with restricted intersection*; PDF grepped: bound on disjoint pairs for cross-$t$-avoiding $(\mathcal A,\mathcal B)$, proved by induction. Attribution fixed, original wording kept visible in the file |
| Fawzi–Parrilo, arXiv:1311.2571 | (added) another write-up of the KW induction | PDF grepped, §2.2 |

## 5. Prior work

Queries: arXiv `abs:"unique disjointness"`, `abs:"unique-disjointness"`, `all:Kaibel AND all:Weltge AND abs:rectangle`, `abs:subcubes AND abs:"linearly independent"`, `abs:Thomassé AND abs:induction`; Sergeev arXiv:2607.27014 (monotone rank of UDISJ, cites KW only); web searches for a non-inductive or linear-algebra proof of the KW lemma and for subcube families without distance one (only the inductive proof and unrelated irredundant-subcube results, e.g. arXiv:1003.2960); MathOverflow search API (`Kaibel Weltge`, `unique disjointness induction`, `rectangle covering unique disjointness`: nothing relevant). Zenodo: `"unique disjointness"`, `"unique-disjointness"`, `Kaibel AND Weltge`, `Barbados AND Thomassé`, `"without induction" AND pairs`, `subcubes AND "linearly independent"`, `1307.3543`: no relevant record.

Classification NEW-EXTENSION. The $2^n$ bound is Kaibel–Weltge's. I checked that their induction works verbatim under the weaker subcube hypothesis: the two pairs excluded in their key step are at distance one, and the restriction maps preserve distances. So the counting statement under the weaker hypothesis is effectively in their proof. What is not in the literature found: a noninductive proof (what the source requests) and the linear independence of the indicators. The proof file now says this.

## 6. Reproducibility

`python3 bijections-and-methods/wave-10-6-unique-disjointness-noninductive/checks/replay_unique_disjointness.py` → `1 2 2 / 2 6 4 / 3 42 8 / 4 1566 16`, exit 0, under 1 s (matches the baseline). Code read: Bron–Kerbosch over all $3^n$ faces with the compatibility "distance ≠ 1", exhaustive over maximal families; independence by elimination mod 101 (sound for independence over ℚ). SANITY-ONLY. Replay section added.

## 7. Changes made

- b89b4e0 [Wave 10.6] Fix source link and a misattributed citation; add prior-work and replay sections
- 5157bef [Wave 10.6] Correct authors of arXiv:1311.2571 in the new prior-work section

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` source_url: `https://web.math.princeton.edu/~pds/barbados2016/openproblems.html` (currently arXiv 1307.3543); the same link in the `RANKING.md` row.
- `catalog.tsv` credit column: "Inequality is Kaibel–Weltge (2013, inductive; their induction also covers the subcube distance-one hypothesis). Retained: the requested noninductive tensor-derivative proof and linear independence of the subcube indicators."
- `ARCHIVE-REQUESTS.md`: the original text cited arXiv:1706.06994 as "Frankl–Kupavskii"; it is Girão–Snyder.
- Rank 210 is fine.
