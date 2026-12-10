---
id: Wave 41.8
rank: 17
path: results/algebra-and-coding/wave-41-8-binary-weight-enumerator-equality/PROOF.md
read: first
date: 2026-12-10
verdict: VERIFIED
scope_change: none
prior_work: NO-EARLIER-MATCH — closest: Vyalyi cs/0304044 (evaluation of one enumerator is GapP-hard); MO 498913 and TheoremDB P2928 list the equality question as open
replay: PASS
computation_role: SANITY-ONLY
status_change: none
math_repairs: 0
open_gaps: 0
confidence: high
depends_on: none
summary: The many-one reduction from #3SAT-equality to equality of binary weight enumerators (and of their values at 2) is correct, so both problems are C_=P-complete; NP-hardness under many-one reductions stays open, as the entry says.
---

## 1. Statement reviewed

EQ-WE = pairs of binary generator matrices whose codes have equal weight enumerator
polynomials; EQ-WE(2) = pairs with equal enumerator values at $x=2$. Both are C_=P-complete
under deterministic polynomial-time many-one reductions; the reduction outputs two
generator matrices of equal size and full row rank that differ in exactly one column.
Corollaries: coNP-hard (many-one), NP-hard (Turing). Source: MO 498913 (COMPARE, main
question; Q2 asks for some $\alpha$ with COMPARE($\alpha$) NP-hard; Q1, the promise
code-equivalence question, is not addressed). The entry is careful not to claim many-one
NP-hardness.

## 2. Proof read

- Membership: $W(B)$ with $B=2^{L+1}$ separates polynomials because coefficients are
  $\le2^L<B$; $W(B)$ and $W(2)$ are #P after row reduction to a basis (added explicitly; the
  original phrase "choose a message in a linear basis" implicitly needs this). OK.
- Source problem: EQ-#3SAT is C_=P-complete (definition of C_=P via two #P functions +
  parsimonious Cook–Levin). OK; written out in the file.
- Selector formula $H$: at $z=0$ the G-variables are frozen to 0 and F's clauses enforced,
  so the two fibres count $\#F$ and $\#G$ exactly. OK.
- Clause block: recomputed $c_{jS}=2^k[S=\emptyset]-(-1)^{a_0\cdot S}$, $m_j=2(2^k-1)$,
  and that each column contributes $(-1)^{b}$ to $w(y{=}1)-w(y{=}0)$, giving
  $2^k\varphi_j(u)$ at $h=1$; the resulting weights $(2^k-1,2^k-1)$ or
  $(2^{k-1}-1,3\cdot2^{k-1}-1)$ give the signed block sum. OK.
- Base columns: injective; total weight $R$ at $h=1$. Last columns $s$ vs $s\oplus h$ agree
  at $h=0$; at $h=1$ their difference is $(1-x)(-1)^s$. Factorisation over $y$ (since
  $(-1)^s=(-1)^z\prod(-1)^{y_j}$) gives
  $W_0-W_1=(1-x)x^R\prod_jP_j(x)\,(\#F-\#G)$. Recomputed by hand and by an independent
  implementation. Prefactor nonzero as polynomial and at 2. OK.

No error found.

## 3. Edge cases and hypotheses

Both counts zero, equal positive counts, unequal counts (all covered by bundled and
independent tests); width-1 gated clauses; tautologies/repeated literals dropped; codes
given with redundant rows (handled by row reduction in membership); different input
lengths (take $L$ the maximum). Many-one NP-hardness would need NP $\subseteq$ C_=P (open),
correctly left open.

## 4. Cited results

| Citation | Use | Verified |
|---|---|---|
| MO 498913 | the question | opened via SE API (body + comments; 0 answers) |
| TheoremDB P2928 | status "Open" (snapshot 1 Aug 2026) | page opened |
| Vyalyi arXiv:cs/0304044 | evaluation hardness (context) | abstract read |
| Vardy 1997 (min distance NP-hard) | context | not opened |
| Simon 1975, Wagner 1986 (C_=P), Fenner–Fortnow–Kurtz 1994 (GapP), Valiant 1979 | definitions/standard facts | not opened; facts used are proved inline |
| Petrank–Roth 1997 | code equivalence (Q1, context) | not opened |

## 5. Prior work

Queries: arXiv `abs:"weight enumerator" AND abs:complexity`, `abs:"weight enumerator" AND
abs:"C_=P"`, `all:"weight enumerator" AND all:equality AND all:hard`,
`abs:"weight distribution" AND abs:"NP-hard"`; web search "deciding whether two binary
linear codes have the same weight enumerator complexity C=P coNP-hard"; the 2026 survey on
code equivalence arXiv:2607.12870 (grep for weight-enumerator comparison: only remarks that
equal enumerators do not imply equivalence); TheoremDB P2928. No earlier treatment of the
equality problem found. Classification NO-EARLIER-MATCH (negative search). Public
AI-proof repositories on github.com were not searched.

## 6. Reproducibility

SANITY-ONLY. Bundled script read: checks all 340 local clause assignments and four full
instances with exact polynomial comparison (not a proxy); ran, PASS, <1 s. Added
`independent_random_instances.py` (re-implemented from the text only): 75 random instances
(17 with zero gap) verify the full identity, polynomial equality iff gap 0, and value-at-2
equality iff gap 0; ~45 s CPU. `checks/REPLAY.md` added.

## 7. Changes made

- 28001c9 [Wave 41.8] Add precise statement, class definitions and omitted proof details
- f9ddc8e [Wave 41.8] Add prior-work section with citations and campaign header
- c46c3d7 [Wave 41.8] Add replay instructions and an independent random-instance check

## 8. Open gaps and coordinator requests

None. Optional precision for `RANKING.md` row 17 blurb: append "(implies coNP-hardness under many-one and NP-hardness under Turing reductions; many-one NP-hardness remains open)."
