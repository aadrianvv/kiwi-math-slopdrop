> **ID:** `Wave 2.4` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2018
> **Target / Source:** [Choi–Lidický–Pfender, 2018](https://arxiv.org/abs/1811.03747)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/04-directed-p4-six-templates.cpp`](checks/04-directed-p4-six-templates.cpp), [`checks/04b-directed-p4-seven-scout.cpp`](checks/04b-directed-p4-seven-scout.cpp), [`checks/04d-directed-p4-seven-canonical.cpp`](checks/04d-directed-p4-seven-canonical.cpp), [`checks/04d-directed-p4-seven-canonical.log`](checks/04d-directed-p4-seven-canonical.log), [`checks/04h-directed-p4-seven-amgm-witnesses.json`](checks/04h-directed-p4-seven-amgm-witnesses.json), [`checks/04i-directed-p4-seven-verify.py`](checks/04i-directed-p4-seven-verify.py), [`checks/04m-directed-p4-invasion-exact.cpp`](checks/04m-directed-p4-invasion-exact.cpp)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/04-directed-p4-six-templates.md`](supporting/04-directed-p4-six-templates.md), [`supporting/04n-directed-p4-one-extra-type.md`](supporting/04n-directed-p4-one-extra-type.md)
> **Scope & Prior-Work Credit:** Credits Choi et al. (2020 v2) for 6/31 lower construction and T_3-free 24/125; retained scope is the upper bound for <=7-vertex templates under arbitrary substitutions.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-2-4.md)

---

# Up to seven vertices per substitution template

**Statement (added in the verification campaign).** An oriented graph is an *iterated substitution with templates of order at most 7* if it is a single vertex, or is obtained from an oriented graph $`T`$ on $`m\le7`$ vertices (the template) by replacing each vertex $`i`$ of $`T`$ by such an iterated substitution $`G_i`$, with every arc (resp. non-adjacency) $`ij`$ of $`T`$ becoming all arcs from $`G_i`$ to $`G_j`$ (resp. no arcs between them). Templates may differ at every node. **Theorem.** Every such oriented graph on $`n`$ vertices contains at most $`n^4/124`$ induced copies of the directed path $`\vec P_4`$ (three arcs $`a\to b\to c\to d`$ and no other adjacencies), so its induced $`\vec P_4`$ density is at most $`24/124+o(1)=6/31+o(1)`$. Since degenerate nodes can be split into two-vertex templates, the class contains every oriented graph whose modular decomposition has all prime quotients of order at most 7. The value $`6/31`$ is attained by the balanced iterated blow-up of $`\vec C_5`$, which belongs to the class.

**Relation to the source.** [Choi–Lidický–Pfender, *Inducibility of directed paths*, Discrete Math. 343 (2020) 112015, arXiv 1811.03747](https://arxiv.org/abs/1811.03747), Conjecture 1 with $`k=4`$, asserts $`I(\vec P_4)=4!/(5^3-1)=6/31`$ over **all** oriented graphs, with the iterated blow-up of $`\vec C_5`$ extremal. This file proves the upper bound only inside the class above; Conjecture 1 for $`k=4`$ remains open (best known upper bound $`\approx0.19356`$ by flag algebras, CLP §4; $`\approx0.193552`$ in Bożyk–Grzesik–Kielak, Discrete Math. 345 (2022) 112874, arXiv 2010.11664).

The bound 6/31 of 04 extends to arbitrary iterated substitutions
with oriented templates on at most **seven** vertices.
This is a computer-assisted partial result on
[Choi–Lidický–Pfender, Conjecture 1](https://arxiv.org/abs/1811.03747);
arbitrary hosts remain open. No priority claim.

As in 04, it suffices to prove F(x)≥0 for nonnegative weights,
where F=(∑x)^4−∑x⁴−124 ∑_{e∈H}∏_{i∈e}x_i and H records the
induced directed P4 sets. Merging a pair absent jointly from all
hyperedges reduces to full two-shadow, and supports up to six
were settled in 04.

For seven vertices, enumerate the 21,480 unlabeled possible
six-vertex parents by marking their exact permutation orbits,
then attach the seventh vertex in each of 3^6 ways. Every seven-
vertex orientation is represented up to labels by relabeling
its first six vertices before the extension. The exact enumeration
records 3,733 labeled full-shadow masks among these extensions,
representing 138 different masks up to labels. Of those, 11 are
maximal under inclusion up to relabeling. Since all weights
are nonnegative, bounding the maximal masks suffices. Source
and replay: 04b, 04d.

For each weight order set x_i=y_i+⋯+y_7, y_i≥0, after relabeling
the hypergraph accordingly. The linear substitution covers the
entire nonnegative cone via these ordered chambers. The exact
coefficients of each transformed F can be calculated without
polynomial software: for a multiset of four y-indices
t₁≤t₂≤t₃≤t₄, a product of four x factors contributes the number
of assignments of its labeled factors to those indices, divided
by the product of the factorials of repeated y multiplicities.
If c_j is the number of these labeled factors whose x-index is
at most t_j, the number is ∏max(0,c_j−j+1). The coefficient
contribution of (∑x)^4−∑x⁴ before division is
24 (t₁t₂t₃t₄−t₁), with indices numbered 1,…,7.

Out of 27,720 distinct ordered chambers in the eleven maximal
masks, the exact checker (04i) certifies:
- 26,916 chambers where every coefficient is nonnegative;
- 790 chambers where merging a chosen weight i entirely into j
  makes F no greater, coefficient by coefficient after the same
  substitution. More precisely, the checked difference is
  (x_i+x_j)^4−x_i⁴−x_j⁴ +124(E_after−E_before). The merged
  expression is nonnegative by the six-vertex proof.
- 14 chambers where a stored integer certificate pays for each
  remaining negative coefficient by weighted squares of binomials
  (equal-weight AM–GM). Each witness uses monomials with exponent
  vectors α,β,γ satisfying β+γ=2α and subtracts a positive integer
  multiple of y^β+y^γ−2y^α from the transformed F. The verifier
  checks both the exponent identity and all residual coefficients
  exactly by integers. No numerical optimization is used in
  verification.

Induction on the substitution tree is identical to 04. This
covers unbounded graph order, but not templates of unrestricted
size.

Reproduce the exact proof checks using C++17 and Python/NumPy;
run in this directory:
  g++ -O3 -std=c++17 04-directed-p4-six-templates.cpp -o six
  ./six
  g++ -O3 -std=c++17 04b-directed-p4-seven-scout.cpp -o seven
  ./seven
  g++ -O3 -std=c++17 04d-directed-p4-seven-canonical.cpp -o can
  ./can >04d-directed-p4-seven-canonical.log
  python 04i-directed-p4-seven-verify.py

## Prior work and what is new

- **Target and lower bound.** Conjecture 1 and the iterated $`\vec C_5`$ construction giving $`6/31`$ are Choi–Lidický–Pfender (arXiv 1811.03747, §1 and §4); they prove the $`\vec T_3`$-free version (their Theorem 3). Bożyk–Grzesik–Kielak (arXiv 2010.11664) list $`\vec P_4`$ among the open four-vertex cases.
- **Method ingredients.** The reduction of the count on an iterated substitution to a weighted inequality on the template, using that the underlying $`P_4`$ has no nontrivial module, is the standard way of analysing iterated blow-ups; the merging of a pair of weights that never share a hyperedge is a Zykov-type symmetrisation step.
- **What this writeup adds.** The weighted inequality $`124E+\sum x_i^4\le1`$ for every oriented template on at most seven vertices (six-vertex case in [`supporting/04-directed-p4-six-templates.md`](supporting/04-directed-p4-six-templates.md) by hand plus an exhaustive classification; seven-vertex case by the exact certificate below), hence the conjectured bound for the whole class above. No earlier statement of the bound for a class of iterated substitutions with templates beyond the $`\vec C_5`$ blow-ups themselves was found (verification campaign, December 2026). The one-extra-type statement of [`supporting/04n-directed-p4-one-extra-type.md`](supporting/04n-directed-p4-one-extra-type.md) is a separate special construction.

## Reproducibility

All four C++ programs and the verifier are **THEOREM-CRITICAL** (the proof is the computation): 04 classifies the six-vertex full-shadow masks used in the supporting proof; 04b and 04d produce the eleven maximal seven-vertex masks; 04i certifies every ordered chamber of those masks in exact integer arithmetic, reading the masks from the log and the AM–GM witnesses from `04h-directed-p4-seven-amgm-witnesses.json`. 04m is needed only for the one-extra-type statement of `supporting/04n`.

Run in a scratch copy of `checks/` (04b writes an intermediate file `04b-directed-p4-seven-masks.txt` that 04d reads):

```
g++ -O3 -std=c++17 04-directed-p4-six-templates.cpp -o six && ./six
g++ -O3 -std=c++17 04b-directed-p4-seven-scout.cpp -o seven && ./seven
g++ -O3 -std=c++17 04d-directed-p4-seven-canonical.cpp -o can && ./can > 04d-directed-p4-seven-canonical.log
python3 04i-directed-p4-seven-verify.py
g++ -O3 -std=c++17 04m-directed-p4-invasion-exact.cpp -o inv && ./inv
```

Expected output (g++ 13.3, Python 3 with NumPy; each step under 1 s):
- `./six`: `Full-shadow labeled masks: 705; maximal labeled masks: 150` and the two types A and B of the supporting file;
- `./seven`: `Unlabeled oriented six-vertex parents: 21480; stored exact seven-vertex full-shadow masks: 3733` (21480 is the number of oriented graphs on six vertices, OEIS A001174);
- `./can`: a log byte-identical to the bundled `04d-directed-p4-seven-canonical.log` (138 classes, 11 maximal);
- verifier: `Verified chambers: 27720 (nonnegative, merge, AM–GM): [26916, 790, 14]`;
- `./inv`: `max 504 (15 maximizers)`.
