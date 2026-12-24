---
id: Wave 45.1
rank: 152
path: bijections-and-methods/wave-45-1-comb-order-polytope-face-lattice/PROOF.md
date: 2026-12-12
verdict: VERIFIED
correctness_basis: targeted read
scope_change: none
prior_work: NO-EARLIER-MATCH — recurrence conjectured on Skirrow's OEIS wiki page (2025); proof is a short corollary of the pyramid/product rules in Freij-Hollanti–Lundström (Math. Scand. 2024) and Lundström–Saud Maia Leite (EJC 2026)
replay: NONE-NEEDED
computation_role: NONE
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The iterated-pyramid formula for face numbers of order polytopes of combs with arbitrary teeth, and hence Skirrow's experimental f-vector recurrence for the Stirling comb, is correct; no written proof was found, but it follows in a few lines from published pyramid and product rules, now credited; the source link is corrected to MO 498714.
---

## 1. Statement reviewed

Let $P$ be a spine $a_1<\dots<a_m$ with an arbitrary finite poset $Q_i$ attached above $a_i$ (no other relations than those generated). With $F_K(z)=\sum_{\emptyset\ne F\le K} z^{\dim F}$, the claim is $F_{\mathcal O(P)}(z)=\sum_{k=0}^m (1+z)^k\prod_{i\le k}F_{\mathcal O(Q_i)}(z)$; for one-point teeth $F_m=\sum_k[(1+z)(2+z)]^k$, and $V_m=1+zF_m$ satisfies $V_m=(1+z)(2+z)V_{m-1}-(1+z)^2$, $V_0=1+z$.

Source: MO 498714 (S. Hopkins, 5 Aug 2025; question on a lattice polytope with Ehrhart polynomial $S(m+t+1,t+1)$, answered by Stanley with the comb poset). The requested item is N. Skirrow's comment of 5 Nov 2025 04:44 UTC ("finding a linear recurrence for the f-vectors experimentally; is there a reference already covering this?"), linking her OEIS wiki page "Stirlingtopes". Opened both (StackExchange API with comments and answers; wiki raw text). Skirrow's polytope is $\{t\in[0,1]^{2d}: t_0\le t_2\le\dots,\ t_{2i}\ge t_{2i+1}\}$ (legs below the body), which is $x\mapsto 1-x$ of the order polytope of Stanley's comb $C_d$; same face lattice. Her recurrence $f(d,k)=2f(d-1,k)+3f(d-1,k-1)+f(d-1,k-2)-(1,2,1)[k]$ in the convention "nullitope degree 0, $d$-face degree $d+1$" is exactly the entry's $V$ recurrence; her closed form $((1+y)^2+y u^{d+1})/(1+3y+y^2)$, $u=(1+y)(2+y)$, also follows (checked by algebra). The entry answers the requested question (a proof) and adds arbitrary teeth. Its header's *Target / Source* link went to the wiki rather than to MO; corrected.

## 2. Correctness

Read in full (the proof is one paragraph). Pyramid step: $a_1$ is the unique minimum, so $x_{a_1}\le x_p$ for all $p$; $x_{a_1}=1$ gives the all-ones point, $x_{a_1}=0$ gives $\mathcal O(P\setminus a_1)$, and $(x-\lambda\mathbf 1)/(1-\lambda)$ maps the slice $x_{a_1}=\lambda<1$ onto the base, so $\mathcal O(P)$ is the pyramid. $P\setminus a_1=Q_1\sqcup P'$ with $P'$ the comb on $a_2,\dots$; order polytope of a disjoint union is the product. Face counts: pyramid $F=1+(1+z)F_B$, product $F_{A\times B}=F_AF_B$ (nonempty faces). Unrolling with $F(\emptyset)=1$ gives the displayed sum. One-point tooth: segment, $2+z$; antichain of $r$: cube, $(2+z)^r$. Recomputed $V_m-uV_{m-1}=1+z-u=-(1+z)^2$. Recomputed $F_1=3+3z+z^2$, $F_2=7+15z+14z^2+6z^3+z^4$, matching Skirrow's rows $d=1,2$.

Scratch check (not bundled; the proof does not depend on it): enumerated faces of $\mathcal O(P)$ as intersections of facet vertex sets for five combs on 6–7 elements (uniform $m=3$; teeth a 2-chain and a 2-antichain; an empty tooth then a V-shaped 3-element tooth then a point; 2-antichain, empty, 2-chain; 3-antichain and a point). All agree with the formula; the uniform case gives $(15,51,80,69,34,9,1)$, Skirrow's row $d=3$.

## 3. Edge cases and hypotheses

Empty teeth ($F=1$) and $m=0$ (point) are covered by the recursion. "No cross-tooth comparabilities" is needed so that deleting $a_1$ disconnects $Q_1$; stated.

## 4. Cited results

| Citation | What the proof uses | How verified |
|---|---|---|
| MO 498714 (Hopkins 2025; Stanley's answer; Gessel's and Skirrow's comments) | source | opened (StackExchange API: body, answers, comments) |
| Skirrow, OEIS wiki "Stirlingtopes" | conjectured recurrence and data | opened (raw wiki text) |
| arXiv:2605.24586 (Boncompagni 2026, second Eulerian identity) | "different enumeration" | abstract read; correct |
| arXiv:2611.11259 (Zhong, 8 Nov 2026, support enumerators of combs) | "not these face recurrences" | full text grepped; combs appear only for support enumerators of preorder polytopes; correct |
| Freij-Hollanti–Lundström, Math. Scand. 130 (2024), arXiv:2312.13890 | (added) ordinal-sum Cor. 1, product formula §5 | opened, §§2–5 read |
| Lundström–Saud Maia Leite, EJC 133 (2026), arXiv:2504.05123 | (added) pyramid rule Prop. 6.1, eq. (6.1) | opened, §6 read |
| Stanley, Two poset polytopes (1986) | (added) definition, vertices | classical; not opened |

## 5. Prior work

Queries. arXiv API (newest first): `abs:"order polytope" AND abs:"f-vector"`, `abs:"order polytope" AND abs:"face numbers"`, `abs:"order polytope" AND abs:Stirling`, `abs:"comb poset"`, `abs:"order polytope" AND abs:tree`, `abs:"order polytopes" AND abs:faces`, `all:Stirlingtope`, `abs:"second-order Eulerian" AND abs:polytope`, `abs:"Stirling permutations" AND abs:polytope`. Relevant hits: Freij-Hollanti–Lundström 2312.13890 (general f-polynomial rules for ordinal sums and disjoint unions; no combs), Lundström–Saud Maia Leite 2504.05123 (pyramid rule; crowns), Fourier 2609.23629 and 2610.40703 (Hibi–Li inequality; grepped, no combs), 2511.03557 (simplex faces), Zhong 2611.11259 (combs, different enumerator). OEIS search for the f-vector rows `1,7,15,14,6,1,1,15,51,80,69,34,9,1` and `15,51,80,69,34,9`: no match. Zenodo API (newest; quoted phrases): `"comb poset"`, `"comb posets"`, `"order polytope" AND comb`, `"order polytopes" AND comb`, `Stirlingtopes`, `"Stirling number lattice polytope"`, `"order polytope" AND Stirling`, `"iterated pyramids"`, `498714` → 0 hits; `"face numbers" AND "order polytope"` → 3 hits (24808483, 4 Dec 2026, products with $C_2$ and $V$; two Hibi–Li notes), and `"order polytope"` (18 hits, incl. 24959052 on crowns) — none about combs.

Classification NO-EARLIER-MATCH: no written statement or proof of the comb formula or of Skirrow's recurrence was found. It is, however, a direct corollary of two published rules (adjoining a minimum = pyramid, $f\mapsto(1+t)f$; disjoint union = product), both stated in Freij-Hollanti–Lundström 2024 and Lundström–Saud Maia Leite 2026; the proof file now says so. The value is answering a specific request in a few lines, not a new technique.

## 6. Reproducibility

Pure proof; no bundled computation and none needed. My scratch face enumeration (Python/sympy, ~5 s) is described in §2 and was not added to the repository.

## 7. Changes made

- 59f13d8 [Wave 45.1] Point the header at MO 498714 and credit the pyramid and product rules

## 8. Open gaps and coordinator requests

No gap. Requests:
- `catalog.tsv` source_url: `https://mathoverflow.net/questions/498714/stirling-number-lattice-polytope` (currently the OEIS wiki page); same link in the `RANKING.md` row.
- `catalog.tsv` credit column: "Credits Skirrow's experimental recurrence (MO 498714 comment, Nov 2025; OEIS wiki Stirlingtopes). Retained: the proof and the arbitrary-tooth formula, a short corollary of the published pyramid and product rules for order polytopes (Freij-Hollanti–Lundström 2024; Lundström–Saud Maia Leite 2026)."
- `RANKING.md` blurb: "Proof of Skirrow's experimental f-vector recurrence for the Stirling comb order polytope (MO 498714), and an iterated-pyramid formula for combs with arbitrary teeth; a short corollary of the published pyramid and product rules for order polytopes. Original Stirling Ehrhart realization is already known and not claimed."
- Rank 152 looks somewhat high for a few-line corollary of published rules; a move down is reasonable.
