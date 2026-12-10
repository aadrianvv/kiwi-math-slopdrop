> **ID:** `Wave 2.4` · **Category:** Partial Theorem
> **Field:** Graphs, algorithms and games · **Source Year:** 2018
> **Target / Source:** [Choi–Lidický–Pfender, 2018](https://arxiv.org/abs/1811.03747)
> **Verification Status:** 🖥️ Computer-assisted proof; computation bundled ([`checks/04-directed-p4-six-templates.cpp`](checks/04-directed-p4-six-templates.cpp), [`checks/04b-directed-p4-seven-scout.cpp`](checks/04b-directed-p4-seven-scout.cpp), [`checks/04d-directed-p4-seven-canonical.cpp`](checks/04d-directed-p4-seven-canonical.cpp), [`checks/04d-directed-p4-seven-canonical.log`](checks/04d-directed-p4-seven-canonical.log), [`checks/04h-directed-p4-seven-amgm-witnesses.json`](checks/04h-directed-p4-seven-amgm-witnesses.json), [`checks/04i-directed-p4-seven-verify.py`](checks/04i-directed-p4-seven-verify.py), [`checks/04m-directed-p4-invasion-exact.cpp`](checks/04m-directed-p4-invasion-exact.cpp)) · Lean 4 not started
> **Supporting Proofs:** [`supporting/04-directed-p4-six-templates.md`](supporting/04-directed-p4-six-templates.md), [`supporting/04n-directed-p4-one-extra-type.md`](supporting/04n-directed-p4-one-extra-type.md)
> **Scope & Prior-Work Credit:** Credits Choi et al. (2020 v2) for 6/31 lower construction and T_3-free 24/125; retained scope is the upper bound for <=7-vertex templates under arbitrary substitutions.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Up to seven vertices per substitution template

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
