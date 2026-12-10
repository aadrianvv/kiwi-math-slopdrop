> **ID:** `Wave 33.3` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2019
> **Target / Source:** [Crepeau et al. (2019/2023), Question 6.2 (arXiv:1908.06189)](https://arxiv.org/html/1908.06189)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_tree_broadcast_profiles.py`](checks/check_tree_broadcast_profiles.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** [Hold resolved: Cleared] Explicit exact tree dynamic program for (t,r)-broadcast domination, FPT in demand r alone (t >= r >= 1); singleton n=1 handled directly (optimum 1); path-bound gap is illustration.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# Exact tree (t,r)-broadcast domination beyond path decompositions

> **Editorial precision note (2026-12-09 review):** Handle the singleton tree $`n=1`$ directly (optimum $`1`$, avoiding any empty edge-cover convention), and apply path-decomposition comparisons to nontrivial trees ($`n \ge 2`$).

**Published Question 6.2 (Crepeau–Harris–Hays–Loving–Rennie–Rojas Kirby–Vasquez).** [On (t,r) broadcast domination of certain grid graphs](https://arxiv.org/abs/1908.06189) (2019 preprint, revised 2023) asks whether the sum of the broadcast domination numbers of the parts of a path decomposition can be improved for trees. The answer is yes: the exact optimum can be computed without any path decomposition, in O(n) time at fixed t,r and in fixed-parameter time in r alone for t≥r. Even the best path-decomposition sum overestimates this exact bound by an unbounded factor at every fixed t>r.

A tower at vertex u contributes max(t−d(u,v),0) to vertex v, and the total at every vertex must reach r. Throughout t≥r≥1.

## Boundary profiles

A piece of a rooted tree has a boundary vertex v through which all distances from the piece to other pieces factor. Distances from a vertex at depth d from v to towers on the other side have the form d+a, where a is the tower distance from v. Represent their cumulative influence by
    P(d)=min(r, ∑_a c_a max(t−d−a,0)),  d=0,...,t−1,
with P(d)=0 for d≥t. Multiplicities c_a may be any nonnegative integers for purposes of hypothetical profiles. An outgoing profile uses the same formula with the piece's selected towers at their distances a. Capping at r preserves any comparison with demand r. Profiles have two operations: capped coordinatewise addition P⊕Q, and shift σP defined by (σP)(d)=P(d+1). Both preserve the profile set.

Let M be the number of possible profiles. The part before the first P(d)<r is a constant prefix of r's. In the remaining tail the signal is uncapped and its nonnegative successive downward differences are nonincreasing: each tower adds 1 per step until its signal drops to zero. Consequently these differences, omitting trailing zeros, form a partition of the first uncapped height j<r. The prefix length and that partition determine the entire profile. Therefore
    M ≤ (t+1)∑_(j=0)^(r−1) p(j) = O(t exp(O(√r))),
with p(0)=1 and the standard partition upper estimate (or use the elementary product bound on the partition generating function at exp(−1/√r)). Enumerate the finite profile set by closure from zero under adding the t one-tower profiles; every actual or hypothetical profile is in this closure. This costs O(t²M) using arrays of length t and hash-consing.

## Exact dynamic program

For each piece at boundary v store D(I,O): minimum number of selected vertices in the piece, producing outgoing profile O at v, such that every vertex of the piece is covered when it receives exterior input I(d) at depth d from v. Entries impossible are infinity. The table semantics require coverage only inside the piece and same threshold r. External profiles may be fictitious; this causes no relaxation at the root where the exterior is zero.

A singleton {v} has only O=0 (cost zero, allowed when I(0)=r) and the one-tower profile at distance zero (cost one; it covers itself since t≥r). For a finished child piece at boundary w with parent v, lift its table to boundary v:
    D_lift(I,O) = min { D_child(σI,B) : σB=O }.
Indeed both the input from outside that child and the output viewed from its parent acquire one graph edge, exactly shifting the corresponding array.

Two disjoint pieces at the same boundary v are merged by
    D_union(I,O) = min_(A⊕B=O) [D_left(I⊕B,A) + D_right(I⊕A,B)].
For each side, towers on the other side deliver precisely the other side's output evaluated at the depth from v. Distances factor through v because the joined pieces consist of unions of distinct child branches, with the singleton root assigned to at most one side. Combining valid solutions counted by the two entries thus covers the union. Conversely, split any solution on the union into its two subsets to recover entries of exactly these types. The pieces are disjoint, so there is no double-counted tower.

At each vertex start with its singleton table and merge its lifted child tables one at a time. At the root return min_O D(0,O). There are n−1 lifts and n−1 merges, and at most M³ choices at any merge; array operations cost O(t). The runtime is O(t² M+nt M³), hence O(n) for fixed parameters. If t−r≥n−1, one vertex suffices in any nonempty tree. Otherwise t<n+r, yielding an algorithm parameterized just by r, with a fixed polynomial dependence on n (and single-exponential in O(√r) outside polynomial factors). The associated exact upper bound never exceeds the path-sum bound, since the union of path solutions is feasible.

## Strict improvement, even after optimizing the decomposition

Fix t>r and take the star with L leaves. Its center alone broadcasts at least t−1≥r to every leaf, so the exact answer is 1. Each edge-disjoint path in any path decomposition of the star contains at most two of its L edges, and each nonempty path requires at least one tower. Thus even the minimum possible sum of path broadcast numbers is at least ceil(L/2), proving an unbounded gap. At t=r a universal strict saving is not claimed (a path with its single-part decomposition already attains equality).

## Prior and scope

The source asks for improving a specific path-decomposition upper bound; this provides a computable exact bound and an unbounded separation. No claim is made of a universal closed-form extremal order bound. The literature on variable-strength **broadcast domination** is different, and [the 2026 fixed-strength (t,r) algorithmic paper](https://www.sciencedirect.com/science/article/pii/S0166218X25007371) treats cographs and parameters based on neighborhood diversity/modular width, not this separator-profile algorithm for trees. Optimization-model articles and the publicly available truncated-square-grid code are related but do not supply this tree algorithm. The internal search and targeted primary-paper/GitHub searches found no identical result. For fixed t,r, qualitative linear-time definability on trees is standard; the explicit state count and FPT guarantee in r with variable t are the useful additions.
