---
id: Wave 3.1
rank: 22
path: results/algebra-and-coding/wave-3-1-minrank-two-projective-line/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: ALTERNATIVE-PROOF — fixed-field NP-completeness of rate half (= minrank <= 2) stated without proof by Maleki–Cadambe–Jafar arXiv:1205.1483 (remark after Thm 4); binary case Dau–Skachek–Chee Thms 4.7, 5.2
replay: ADDED-PASS
computation_role: SANITY-ONLY
status_change: ⬜→⚙️
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none (uses Dau–Skachek–Chee Thm 5.1 optionally; own gadget given)
summary: The projective-line characterisation (minrank_q <= 2 iff the complement is fairly (q+1)-colourable) and the fixed-q NP-completeness proof are correct, but the NP-completeness statement for fixed fields was already asserted by Maleki–Cadambe–Jafar, so credit was corrected.
---

## 1. Statement reviewed

For a prime power $q$ and a loopless digraph $D$ on $n\ge1$ vertices: (a)
$\mathrm{minrk}_{\mathbb F_q}(D)\le2$ iff $\bar D$ is fairly $(q+1)$-colourable, and
$\mathrm{minrk}=1$ iff $D$ complete; (b) for each fixed $q$, deciding
$\mathrm{minrk}_{\mathbb F_q}(D)=2$ is NP-complete, even when $\bar D$ is acyclic with
out-degree $\le2$ and longest path $\le2$ arcs; (c) fair $k$-colourability equals
$k$-colourability of an explicit quotient (loop-free test when $q+1\ge$ #classes or the
field is infinite). Catalog wording says "nonbinary"; the proof covers all $q$ ($q=2$ is
Dau–Skachek–Chee).

## 2. Proof read

- (⇒) $M=UV$ with $u_i,v_j\in\mathbb F_q^2$; $u_i,v_i\ne0$; complement out-neighbours of
  $i$ lie in the line $\ker u_i$, which does not contain $v_i$; colour by the line of
  $v_j$. (C1),(C2) checked. OK.
- (⇐) Representatives on the $q+1$ lines; row functional with kernel the common line of
  the out-neighbourhood, nonzero on $v_i$ by (C1). OK.
- Rank one iff complete: OK (folklore; DSC Prop. 4.3).
- Quotient: (C2) ⇔ constant on generated classes; (C1) ⇔ proper on quotient edges,
  impossible with self-loops. OK (explanation added).
- NP membership: certificate = fair colouring + non-completeness. OK.
- Gadget: $s_{ab}\to a$, $s_{ab}\to r_{ab}$ force $\varphi(a)=\varphi(r_{ab})$ and
  $r_{ab}\to b$ forces $\ne\varphi(b)$; converse colouring exists for $k\ge2$. The
  complement digraph is not complete when $X$ has an edge. Structural restrictions
  (acyclic, out-degree $\le2$, paths $\le2$ arcs) checked. Fixed-$k$ colouring
  NP-completeness via joining a $(k-3)$-clique: OK.

No error found.

## 3. Edge cases and hypotheses

$n=1$ (complete, min-rank 1); empty complement neighbourhoods; edgeless $X$ (sent to a
fixed yes-instance); $q=2$ reproduces DSC Thm 4.7; infinite fields (no palette bound).
Large-field threshold: the characterisation gives the exact palette $q+1$, slightly
sharper than MCJ's sufficient $|\mathbb F|\ge Z$.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| Dau–Skachek–Chee, IEEE TIT 60(3) 2014, 1515–1527 (arXiv:1202.1150): Def 4.5, Thm 4.7, Cor 4.8, Thm 5.1, Thm 5.2, Prop 4.3 | definitions, binary case, optional hardness route | journal PDF (author copy) opened and read |
| Maleki–Cadambe–Jafar, arXiv:1205.1483 (IEEE TIT 60(9) 2014 5402–5432): §4.2 alignment subsets, Cor 1, Thm 4 and following remark | prior statement of fixed-field NP-completeness, large-field test | arXiv PDF opened, §4.2 read; journal metadata via web search |
| Ebrahimi–Jafari Siavoshani, arXiv:1408.7019, Thm 2 | homomorphism characterisation (related) | PDF opened, Thm 2 read |
| Chawin–Haviv, arXiv:2301.00732, §1 | state of the art cites only binary rank-two hardness | PDF opened, §1 read |

## 5. Prior work

Queries: arXiv `abs:minrank AND abs:"NP-hard"`, `abs:min-rank AND abs:digraph AND
abs:two`, `abs:"fair coloring" AND abs:digraph`, `abs:minrank AND abs:digraph`,
`abs:"index coding" AND abs:"rank two"`; followed DSC's reference [17] (Maleki et al.).
Finding: MCJ §4.2 introduces "alignment relations/subsets" — exactly the generating pairs
and classes of the quotient here — and, after Theorem 4, state: "Finding the minimum number
of alignment subsets for a feasible problem is, however, NP-hard. As a consequence,
deciding the feasibility of e.g., rate half, when both the field F and the number of
channel uses n is fixed, is NP-complete." No proof is given there. Hence the statement
of (b) for general fixed fields is in the literature (asserted), and the entry's
contribution is a complete proof plus the clean projective-line form of (a). The entry
did not cite MCJ (it said the result "recovers the large-field polynomial-time regime"
without credit). Classification ALTERNATIVE-PROOF (one could argue KNOWN-RESULT; the
second reader should decide). Credit line and a prior-work section corrected.

## 6. Reproducibility

The proof needs no computation. Added `checks/sanity_minrank_two.py` (SANITY-ONLY,
standard library): exhaustive matrix search vs fair colouring for all digraphs on
$\le4$ vertices over $\mathbb F_2$ and $\le3$ over $\mathbb F_3,\mathbb F_4,\mathbb F_5$
(GF(4) by tables; for $q\ge3$, $n\le3$ these rows mainly test the self-loop and rank-one
criteria, a stated limitation), and the gadget vs $k$-colourability for all 1094 labelled
graphs with an edge on $\le5$ vertices, $k=3,4$. PASS, ~10 s CPU. `checks/REPLAY.md` added;
status line changed to ⚙️.

## 7. Changes made

- 0530668 [Wave 3.1] Add precise statement and definitions
- 623e41b [Wave 3.1] Credit Maleki-Cadambe-Jafar and add prior-work section
- 6f57c8d [Wave 3.1] Add first bundled check (sanity-only) and replay instructions

## 8. Open gaps and coordinator requests

No mathematical gaps. Shared-file edits requested:

- `catalog.tsv`, Wave 3.1: `status` and `has_checks` → `⚙️`. `credit_and_scope_notes` → "Complete proof of exact-two NP-completeness for each fixed finite field via fair (q+1)-colouring of the directed complement. Binary case: Dau–Skachek–Chee (Thms 4.7, 5.2). The fixed-field NP-completeness was already stated, without proof, by Maleki–Cadambe–Jafar (arXiv:1205.1483, remark after Thm 4), whose alignment subsets are the quotient classes used here."
- `RANKING.md` row for Wave 3.1: status ⬜ → ⚙️; append to blurb "The fixed-field statement was asserted without proof by Maleki–Cadambe–Jafar (2012/2014); this entry supplies the proof." Consider whether rank 22 is still appropriate given the prior assertion.
