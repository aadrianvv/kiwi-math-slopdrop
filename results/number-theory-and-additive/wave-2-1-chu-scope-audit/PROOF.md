> **ID:** `Wave 2.1` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2019
> **Target / Source:** [Chu, When Sets Are Not Sum-dominant, arXiv:1903.03533](https://arxiv.org/abs/1903.03533)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/01g-Chu-arbitrary-ordering-completion.md`](supporting/01g-Chu-arbitrary-ordering-completion.md), [`supporting/01-Chu-integral-center-displacement.md`](supporting/01-Chu-integral-center-displacement.md), [`supporting/01b-Chu-short-second-progression.md`](supporting/01b-Chu-short-second-progression.md), [`supporting/01c-Chu-integral-center-with-overlaps.md`](supporting/01c-Chu-integral-center-with-overlaps.md), [`supporting/01d-Chu-denominator-two.md`](supporting/01d-Chu-denominator-two.md), [`supporting/01e-Chu-nonintegral-offset-final-branch.md`](supporting/01e-Chu-nonintegral-offset-final-branch.md)
> **Scope & Prior-Work Credit:** Credits Chu (2020, equal steps) and Kumar–Mohan–Pandey (May 1, 2026, most unequal-step cases). Retained contribution: completion of the two explicitly excepted cases (gcd(q_1,q_2)>1 and q_1=2 with q_2 odd) plus ordering/nested-span completion in 01f–01g.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Chu proof packet: precise combined scope
**Superseded by the full ordering completion in 01g.**

The five notes now prove the inequality for every noninteger 0<x<L when
X={0,...,L}, Y={x+ip/q:0≤i≤m}, p>q≥2 in lowest terms, and x is
rational. For x off the step lattice use 01-Chu-integral-center-displacement.
For x on it, use 01b for m<q or L<p, 01c for integral t, 01d for
q=2 with nonintegral t, and 01e for q≥3 with nonintegral t.
In 01c and 01d the q=2 integral-start case is not explicitly treated;
it is not among the noninteger starts claimed in the two published
denominator exceptions. Thus **the new self-contained claim is every
noninteger x in this normalized overlap setting**, plus the integer
x cases handled by individual lemmas. Treat integer x, q=2,
integral t via the cited paper's §4.3 or verify independently.

This dispatches both named denominator exceptions of
[Kumar–Mohan–Pandey (2026), Theorem 2](https://math.colgate.edu/~integers/aa58/aa58.pdf)
**in their stated proof normalization**. Before claiming a full answer to
[Chu, Conjecture 17](https://arxiv.org/abs/1903.03533), substantiate the
ordering and normalization for arbitrary starts, steps and spans.
The 2026 paper proceeds with d>1 after labeling the earlier starting
progression X, but these two properties cannot trivially be imposed
together. For example, the longer-step progression can extend strictly
beyond both ends of the shorter-step span, so even reflection cannot move
its starting point into the shorter-step span. This is a scope-audit
item, not a purported counterexample to either theorem or conjecture.
Also track equal starts, endpoint-touching, disjoint spans, equal steps,
and the paper's omitted §4.3 integer-start argument. No priority claim.

Exact set replays for the main new steps passed 481,911 (01b),
407,638 (01c), 80,465 (01d), and 216,090 (01e) configurations.
They verify the set identity and inequality; the notes supply proofs
rather than inferring the general result from these checks.
