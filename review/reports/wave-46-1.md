---
id: Wave 46.1
rank: 182
path: results/graphs-and-algorithms/wave-46-1-neighborhood-color-class/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: Lean + read
scope_change: none
prior_work: NO-EARLIER-MATCH — MO 445777 and Math.SE 4660329 unanswered; the three-deletion matching step is a case of Zhang–Sun (arXiv:1212.3940)
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: Complements of the Andrásfai graphs on 6r−1 vertices (r≥2) are noncomplete members of MO 445777's class H (χ=3r); the matching criterion and the explicit three-deletion matchings are correct, and Lean checks the 11-vertex case exactly as stated.
---

## 1. Statement reviewed

Optimal colouring = proper colouring with χ(G) colours. $G\in\mathcal H$ iff for every $v$ and every nonempty
independent $S\subseteq N(v)$ there is an optimal colouring $c$ with $v$ alone in its colour class and
$S=c^{-1}(\alpha)\cap N(v)$ for some $\alpha$. Claim: for $r\ge2$, $G=\overline{F}$ with $F$ the Andrásfai graph
on $N=6r-1$ vertices (circulant, gaps ≡ 1 mod 3) is noncomplete, in $\mathcal H$, and $\chi(G)=3r$.

Source: MO 445777 (Alma Arjuna, 29 Apr 2023; class $\mathcal H$ added in revision 7, 14 Sep 2023 — I diffed the
revisions; revision 10 of 1 Aug 2024 is a one-word change), cross-posted as Math.SE 4660329. Both have no
answers. The question asks exactly whether a noncomplete graph lies in $\mathcal H$; the entry answers yes. As
$\mathcal H\subseteq\mathcal G$, it also answers the original class-$\mathcal G$ question (noted in the file). The
entry's date "target sharpened in 2024" was wrong; corrected to September 2023. Added a Statement paragraph.

Lean (SCOPES.md row 🟡, `KiwiLean/Wave46_1.lean`, statements read): `graph` on `Fin 11` with
`Adj x y := x ≠ y ∧ (y-x).val % 3 ≠ 1` (the complement of the 11-vertex Andrásfai graph); `chromatic_six`;
`noncomplete_class_H : graph ≠ ⊤ ∧ χ = 6 ∧ ∀ v S, S.Nonempty → S ⊆ N(v) → S independent → ∃ c : Coloring (Fin 6), a,
(v alone in its colour) ∧ (∀x, x ∈ S ↔ Adj v x ∧ c x = a)`. This is exactly the $r=2$ case of the theorem (a
6-colouring is optimal as χ=6). Badge and "Checked scope" accurate. Lean does not cover the family $r\ge3$.

## 2. Correctness

Read in full the part Lean does not cover:
- Matching criterion: colour classes of $\overline F$ are cliques of $F$ (≤ 2 vertices, triangle-free), so
  $\chi=N-\nu(F)\ge(N+1)/2$; $F-v$ has a perfect matching ⇒ equality with $v$ a singleton class. $S=\{x,y\}$
  (an $F$-edge, both non-neighbours of $v$ in $F$): perfect matching of $F-\{v,x,y\}$. $S=\{x\}$: a common
  $F$-neighbour $y$ of $v,x$ (diameter 2) is outside $N_G(v)$, so the class $\{x,y\}$ traces exactly $\{x\}$.
  Independent sets of $G$ in $N_G(v)$ have size ≤ 2, so the cases are exhaustive. ✓
- Andrásfai facts: undirected (N ≡ 2 mod 3), triangle-free (gaps sum to N), diameter 2 (offset $k+x$). ✓
- Three-deletion matchings: all-even case; two odd paths facing across one deleted vertex, gap-4 edge
  $p_{\rm end}$–$q_{2}$ restoring parity; both singletons: deleted 0,2,4, edges (1,5), (3,10), even ranges
  6..9 and 11..N−1. All cases covered. ✓ Also implied by Zhang–Sun (checked abstract: connected
  vertex-transitive, odd order ≥ 5, not a cycle ⇒ 3-factor-critical).
No error.

## 3. Edge cases and hypotheses

$r\ge2$ (N ≥ 11) is needed for the (3,10) edge; N = 5 (r = 1, the 5-cycle) is excluded and indeed $C_5$ is
not 3-factor-critical. No minimality claim is made.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 445777 / Math.SE 4660329 | question | opened (API, incl. revision history) |
| Zhang–Sun, arXiv:1212.3940 | alternative source of 3-factor-criticality | abstract read; hypotheses hold (circulant, odd order ≥ 11, not a cycle) |
| Łuczak–Polcyn–Reiher, arXiv:2002.01498 (JGT 98 (2021)) | reference for Andrásfai graphs | abstract and metadata |

## 5. Prior work

MO/MSE threads: no answers; comments (bof, Jeřábek, Lavrov, Bogdanov, Louis D) give necessary conditions
and clarify the definition. arXiv: `abs:Andrásfai AND abs:complement` (3, unrelated), `abs:"3-factor-critical" AND
abs:coloring` (0). Zenodo: `"445777"` (0), `"Andrásfai" complement coloring neighborhood`, `Andrasfai complement
optimal coloring unique color vertex neighborhood`, `"graph with strange property"` (0), `"Alma Arjuna"` (0),
`noncomplete graph optimal coloring vertex own color neighborhood color class independent set MathOverflow`,
`"factor-critical" complement coloring neighborhood trace` — nothing relevant. Web search on the question title:
nothing. Classification NO-EARLIER-MATCH.

## 6. Reproducibility

`python3 checks/check-color-neighborhood-odd-complement.py` from a temp dir: exit 0, 0.44 s; N = 11, 17, 23 report
no bad cases and 0 bad triples; last line `29880 direct 3-deletion perfect-matching witnesses up to order 101.`
(matches baseline). Code read: the constructive matcher implements the case analysis and asserts each output is
a perfect matching of the right vertex set with gaps ≡ 1 mod 3. SANITY-ONLY (the proof is by hand; Lean checks
N = 11). Lean not built (per brief). Added a Reproducibility section.

## 7. Changes made

- 9ad1c3e [Wave 46.1] State the class-H theorem, date the edit correctly, cite Zhang-Sun precisely, document the replay

## 8. Open gaps and coordinator requests

None. Requests:
- `RANKING.md` blurb / `catalog.tsv` scope: "MathOverflow 445777 (class H, Sept 2023 edit): the complements of the Andrásfai graphs on 6r−1 vertices, r≥2, are noncomplete members, with chromatic number 3r; Lean checks the 11-vertex case."
- `catalog.tsv` credit column: "Three-deletion matching property also follows from Zhang–Sun, 3-factor-criticality of vertex-transitive graphs (arXiv:1212.3940). Andrásfai graphs classical."
- Rank 182 fine.
