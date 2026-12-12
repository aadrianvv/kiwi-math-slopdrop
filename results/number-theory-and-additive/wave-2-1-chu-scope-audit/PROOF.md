> **ID:** `Wave 2.1` · **Category:** Result on Externally Posed Problem
> **Field:** Number theory and additive combinatorics · **Source Year:** 2019
> **Target / Source:** [Chu, When Sets Are Not Sum-dominant, arXiv:1903.03533](https://arxiv.org/abs/1903.03533)
> **Verification Status:** ⬜ Pure proof · Lean 4 not started
> **Supporting Proofs:** [`supporting/01g-Chu-arbitrary-ordering-completion.md`](supporting/01g-Chu-arbitrary-ordering-completion.md), [`supporting/01-Chu-integral-center-displacement.md`](supporting/01-Chu-integral-center-displacement.md), [`supporting/01b-Chu-short-second-progression.md`](supporting/01b-Chu-short-second-progression.md), [`supporting/01c-Chu-integral-center-with-overlaps.md`](supporting/01c-Chu-integral-center-with-overlaps.md), [`supporting/01d-Chu-denominator-two.md`](supporting/01d-Chu-denominator-two.md), [`supporting/01e-Chu-nonintegral-offset-final-branch.md`](supporting/01e-Chu-nonintegral-offset-final-branch.md)
> **Scope & Prior-Work Credit:** Conjecture of Chu (J. Integer Seq. 22 (2019), Art. 19.3.7, Conjecture 17); equal steps proved by Chu (Integers 20 (2020) #A87), disjoint spans and all overlapping cases except two denominator families by Kumar–Mohan–Pandey (Integers 26 (2026) #A58, Theorems 1–2). Retained contribution: a self-contained proof covering the two excepted families (gcd(q₁,q₂)>1 and q₁=2 with q₂ odd) and arbitrary ordering/nested spans (supporting notes 01, 01b–01e, 01g), hence the full conjecture.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-2-1.md)

---

# Chu proof packet: precise combined scope

## Statement and map of the proof (verification campaign, 2026-12)

**Theorem (Chu's Conjecture 17).** Let $`P_1=\{a+id_1:0\le i<n_1\}`$ and $`P_2=\{b+jd_2:0\le j<n_2\}`$ be nonempty finite arithmetic progressions of integers ($`d_1,d_2\ge1`$). Then $`A=P_1\cup P_2`$ is not sum-dominant: $`|A+A|\le|A-A|`$.

Source: H. V. Chu, *When sets are not sum-dominant*, J. Integer Seq. 22 (2019), Art. 19.3.7 (arXiv:1903.03533), §6, Conjecture 17. The text below this section is the author's earlier scope note and is kept for the record; it predates [`supporting/01g-Chu-arbitrary-ordering-completion.md`](supporting/01g-Chu-arbitrary-ordering-completion.md), which completes the argument. The proof is organized as follows. Rescale so that the smaller step is $`1`$: $`X=\{0,\dots,L\}`$, $`Y=\{x+ip/q:0\le i\le m\}`$ with $`p/q\ge1`$ in lowest terms and $`x`$ rational.
- [`01b`](supporting/01b-Chu-short-second-progression.md): the exact identity $`|A-A|-|A+A|=|(-C)\setminus(U\cup V\cup C)|-|V\cap B|+|V\cap(B-t)|`$ with $`U=X-X`$, $`V=Y-Y`$, $`C=Y-X`$, $`B=U\setminus C`$, $`t=2x+mp/q-L`$, valid for every configuration.
- [`01g`](supporting/01g-Chu-arbitrary-ordering-completion.md): reflection to $`t>0`$; the case $`K=\lfloor\min(mp/q,L)/p\rfloor=0`$; equal steps; integer $`x`$ with $`q=1`$; the extension of 01c/01e to $`x\ge0`$; $`q=2`$ with integer $`x`$; nested spans $`x<0<L<x+mp/q`$.
- [`01`](supporting/01-Chu-integral-center-displacement.md), section *Wider extension*: every $`x\notin(1/q)\mathbb Z`$ (this contains Kumar–Mohan–Pandey's exception (ii) and the part of exception (i) with $`q_1\nmid q_2`$).
- [`01c`](supporting/01c-Chu-integral-center-with-overlaps.md), [`01d`](supporting/01d-Chu-denominator-two.md), [`01e`](supporting/01e-Chu-nonintegral-offset-final-branch.md): $`x\in(1/q)\mathbb Z`$ noninteger with $`0<x<L`$, for integral $`t`$, for $`q=2`$ and for $`q\ge3`$ with nonintegral $`t`$ respectively.

No computation is part of the proof. The exact-set replays mentioned at the end of the old note below are not bundled with this entry.

## Prior work and what is new

- Chu (2019, Conjecture 17) posed the problem and noted that disjoint spans are easy; Chu, *The union of two arithmetic progressions with the same common difference is not sum-dominant*, Integers 20 (2020) #A87 (arXiv:1906.03793), proves the case $`d_1=d_2`$.
- Kumar–Mohan–Pandey, *The union of two arithmetic progressions with different common differences is not an MSTD set*, Integers 26 (2026) #A58 (published 1 May 2026): Theorem 1 proves the case $`\max P_1<\min P_2`$; Theorem 2 proves the overlapping case except when, writing $`(x_2-x_1)/d_1=s_1+p_1/q_1`$ and $`d_2/d_1=s_2+p_2/q_2`$ with $`0<d_2<(m_1-1)d_1`$, either (i) $`\gcd(q_1,q_2)>1`$ or (ii) $`q_1=2`$ and $`q_2`$ odd.
- **What is new here:** a self-contained proof of all cases, built on the exact identity of 01b, which in particular settles the two families left open by Kumar–Mohan–Pandey and does not depend on their ordering normalization. A search in December 2026 found no other proof of the remaining cases.

---

# Earlier scope note (kept for the record)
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
