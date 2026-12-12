---
id: Wave 43.6
rank: 129
path: partials/wave-43-6-manhattan-determinant-entropy/PROOF.md
date: 2026-12-11
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NEW-EXTENSION — determinant–tree identity in MO 514626 answers 514794/514904; tree entropy Lyons CPC 2005 Thm 3.3, McKay 1983 Thm 4.5
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: medium
depends_on: none
summary: The exponential rate lim M_n^{1/n}=27/4 for the maximal Manhattan-distance determinant of a permutation, the local-tree characterization and the step-k barrier 2e^{4G/π} are correct applications of the MO 514626 determinant formula and Lyons/McKay tree entropy; the source MO 515045 could not be opened, Lyons/McKay numbering and the MO answers are now credited.
---

## 1. Statement reviewed

$M_n=\max_{\pi\in S_n}|\det(|i-j|+|\pi(i)-\pi(j)|)|$. Proved: (1) $\tfrac34 m2^m\tau\le|\det D_\pi|\le m2^m\tau$ ($m=n-1$, $\tau$ = spanning trees of the union multigraph of the two Hamilton paths); (2) $\lim M_n^{1/n}=27/4$ with an explicit greedy family; (3) $|\det D_{\pi_n}|^{1/n}\to27/4$ iff the unions converge locally to $T_4$; (4) step-$(1,k)$ families with $o(n)$ edits have rate $\le2e^{4G/\pi}\approx6.4198$, attained at $k=\lfloor\sqrt n\rfloor$; step 3 gives $1+\sqrt5+\sqrt{2+2\sqrt5}\approx5.7801$. Exact $M_n$ not determined — correctly filed in `partials/`.

Source: the link MO 515045 returns "Page not found" (as for a deleted question); the SE API returns no item; Wayback has no snapshot; the question is not in the question list of the author of MO 514626 (deleted questions are not listed). IDs 515044/515046 date from 8 Sep 2026, so 515045 was posted then. The file's paraphrase ("determine $M_n$ exactly, perhaps with a disjoint step-three construction") is therefore unverified; the file now says so and carries a self-contained statement. The neighbouring question MO 514626 (Philip Weiss, Aug 2026, the minimum $(n-1)4^{n-1}$) was opened with all answers and comments.

## 2. Correctness

Targeted read of every paragraph. Checked in full:
- Item 1 against the exact formula of MO answers 514794/514904 ($|\det|=m2^m\tau(1-E/2m)$, $0\le E\le(m-1)/2$): gives exactly the entry's sandwich. The entry's own Schur-complement derivation is coherent with it.
- Lyons Thm 3.3 hypotheses: finite connected graphs, bounded average degree (≤4), multigraphs allowed (adjacency matrix counts edges, l. 125 of v7); tight ⇒ subsequential limits; limits are 4-regular (≤4 deficient vertices). Upper bound via path-lifting domination of return probabilities by $T_4$; $h(T_4)=\log(27/8)$ (Example 3.16, formula $(2s-1)^{2s-1}/[4s(s-1)]^{s-1}$ at $s=2$). So $\limsup M_n^{1/n}\le 2\cdot27/8$.
- Lower bound: random pair of Hamilton cycles — expected number of short cycles $O_r(1)$ argument coherent; greedy construction: new edges create no cycle of length $\le r+1$, fallback ≤$1+4\sum_{i<r}3^i\le O(n^{1/3})$ vertices, $r\to\infty$ — correct.
- Necessity in (3): strict excess of some return probability for a non-tree limit, then compactness — correct (this is McKay's Thm 4.5 argument, as in Lyons Remark 3.4).
- Step-3 symbol: $4-2\cos\theta-2\cos3\theta=(2-2\cos\theta)[(2\cos\theta+1)^2+1]$ verified by hand ($\cos3\theta=4c^3-3c$); radical value checked by the replay.
- Step-$k$ barrier: Cayley quotient of $\mathbb Z^2$ by $(a,b)\mapsto a+bk$ — closed walks project, so return probabilities dominate those of $\mathbb Z^2$; $2e^{4G/\pi}=6.4198$ recomputed; attainment at $k=\lfloor\sqrt n\rfloor$ correct ($0<|a+bk|<n$ for fixed $(a,b)\ne0$, $\gcd(n,k)\le\sqrt n$ stitches).
Not re-derived line by line: the $O_r(n^{-r})$ probability estimate for prescribed two-coloured cycles (standard, coherent).
Recomputed: $M_2..M_9$ by exhaustive search (4, 36, 320, 2592, 18960, 147456, 1064960, 7569408), $M_9/M_8\approx7.1$, consistent with a limit 6.75.

## 3. Edge cases and hypotheses

Common edges are kept doubled (2-cycles), consistent with the determinant formula. $n$ divisible by 3 in the step-3 family handled by $O(1)$ stitching. Statement (3) concerns limits along the full sequence; fine.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 515045 | the question | could not open (404, no API item, no archive) |
| MO 514626 + answers 514794, 514904 (credit added) | exact determinant formula, energy bound | opened via API, read |
| Lyons arXiv:math/0212165v7, CPC 14 (2005) 491–522 | Thm 3.3, Ex. 3.16, Remark 3.4 | opened PDF; entry's "Theorem 3.2"/"Example 1" corrected to 3.3/3.16 |
| McKay, Eur. J. Combin. 4 (1983) 149–160 (added) | 4-regular bound and strictness | Crossref metadata; content as quoted by Lyons Remark 3.4 |
| Graham–Lovász, Adv. Math. 29 (1978) 60–88; Graham–Pollak 1971 (added) | path distance inverse / determinant | Crossref metadata (G–L); G–P via the MO comment of Amir |
| Shrock–Wu, J. Phys. A 33 (2000) 3881 | $h(\mathbb Z^2)=4G/\pi$ | arXiv metadata; value classical |

## 5. Prior work

Queries: Zenodo API (newest, 25) `"Manhattan distance matrix" AND permutation` (0), `"Manhattan" AND determinant AND permutation` (0), `"two Hamiltonian paths" AND determinant` (0), `"tree entropy" AND "Hamiltonian"` (0), `"distance matrix" AND "Hamiltonian paths" AND "spanning trees"` (0), `Manhattan AND determinant` (7, unrelated), `permutation AND "distance matrix" AND determinant` (2, unrelated), `"Manhattan distance" AND permutation` (1, unrelated). arXiv API (date-sorted): `abs:Manhattan AND abs:determinant AND abs:permutation`, `abs:"distance matrix" AND abs:"two paths"`, `abs:"distance matrices" AND abs:"Hamiltonian paths"` (all 0), `abs:"tree entropy" AND abs:determinant` (Lyons 2002/2007, unrelated others). SE API search on MO: `Manhattan distance permutation`, `two Hamiltonian paths determinant` → only MO 514626. Web: "mathoverflow maximum determinant Manhattan distance matrix permutation step three construction" → nothing on the maximum. OEIS: 36,320,2592,18960 and 320,2592,18960,147456 → no match.

Classification NEW-EXTENSION: item 1 is in the MO 514626 answers; the rate, characterization and barrier are a direct application of Lyons/McKay, apparently not written down before. Credit added to the file.

## 6. Reproducibility

`python3 partials/wave-43-6-manhattan-determinant-entropy/checks/replay-manhattan-entropy.py` → exit 0, 0.35 s, two expected lines (matches baseline). Code read: exact Bareiss determinants and Kirchhoff counts for 675 random/identity pairs ($n\le16$) checking the sandwich; float check of the radical; exact closed-walk count comparison $\mathbb Z^2$ vs circulant. SANITY-ONLY; the proof does not depend on it. Exact command and expected output added to the file.

## 7. Changes made

- de0383d [Wave 43.6] State the theorem; credit the MO 514626 answers, McKay and Lyons correctly

## 8. Open gaps and coordinator requests

No mathematical gap. Source unverifiable: please ask the archive (ARCHIVE-REQUESTS) for the text of MO 515045 as captured when the entry was drafted. Original paraphrase kept in the file. `catalog.tsv` credit column suggestion: "Exact determinant–tree identity: MO 514626 answers 514794 (fivestarfoxxy) and 514904 (Amir); tree entropy: Lyons CPC 2005 Thm 3.3, McKay 1983. New: lim M_n^{1/n}=27/4, local-tree characterization, step-k barrier 2e^{4G/π}. Source MO 515045 no longer accessible." Rank 129 seems fine for a partial result.
