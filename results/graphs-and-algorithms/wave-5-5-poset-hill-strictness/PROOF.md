> **ID:** `Wave 5.5` · **Category:** Result on Externally Posed Problem
> **Field:** Graphs, algorithms and games · **Source Year:** 2012
> **Target / Source:** [Hopkins–Weiler, Order 33(2), remarks after Conjecture 7](https://arxiv.org/abs/1208.5718)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check_poset_hill.py`](checks/check_poset_hill.py)) · Lean 4 not started
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

---

# The Hopkins–Weiler hill inequality: when it is strict

**Theorem.** Let A be the three-element hill pattern with its top in the middle, and B the same hill with its top last. For every finite poset P, the number of A-avoiders is at most that of B-avoiders. Moreover, the inequality is strict exactly when P contains either of the two induced posets R₁, R₂ in [Hopkins–Weiler, remarks after Conjecture 7](https://arxiv.org/abs/1208.5718).

The weak inequality has a prior public proof: [William Deng's 3 November 2026 note](https://www.samuelfhopkins.com/docs/poset_pattern_avoidance.pdf), attributed and linked [by Sam Hopkins](https://mathoverflow.net/questions/212683/pattern-avoidance-in-poset-permutations). The candidate contribution here is the **full strictness characterization**; Deng's note does not state it. For completeness, Section 1 reproduces the mechanics in fresh wording and fills out the cases its Claim 2 leaves implicit. Sections 2–4 prove strictness.

**Notation.** Write x ∥ y when distinct elements are incomparable. A triple in position order is A if its first and last entries are incomparable below its middle; it is B if its first and middle entries are incomparable below its last. The end and middle of an occurrence are its third and second indices. In R₁ there are z<u<y and x<y with x ∥ z and x ∥ u. R₂ has five elements a,x,b,y,t with precisely the strict comparisons a<y, x<y, x<t, b<t. An admissible word means a permutation of P with no A ending strictly after any B ends. This includes every A-avoider and every B-avoider.

## 1. Audited prior injection and its reverse

Given a word w with a B, choose its least end k and, among those, least middle j; swap j and k to obtain S(w). Before the swap let x=wⱼ, y=wₖ and u=wᵢ for a witness i<j, so u,x<y and u ∥ x. After the swap (i,j,k) is A. The value Σₚ p λ(wₚ), where λ is the rank in any fixed linear extension of P, decreases strictly, since x<y and j<k. Thus iteration ends at a B-avoider.

For an admissible input, the least B end in the result cannot be less than k. An end before j is unchanged; an end at j with new top y would have given a B at k with middle less than j before the swap; an end h strictly between j and k could only be new by using y at position j as a bottom. In that case x and u were both below wₕ and incomparable, giving a B at h before the swap.

There is also no new A ending at any r>k. Write z for its last entry and p<q<r for its indices. If q=j, then its top y was originally at k, and p<j yields the same A before the swap. If q=k, its top x was replaced by the larger y in the original at k, and its bottom at p cannot be j (y is not below x); the same indices gave A in the original. If p=j and q>k, use the original position k of bottom y instead of j. If p=j and j<q<k, then y<w_q would have made u,x an incomparable pair below w_q before k in the original, contradicting minimality. If p=k, then q>k and the original position j of x works instead. If neither p nor q is swapped, the occurrence was already present. Admissibility forbids any original A ending after k, so the resulting word remains admissible.

Finally, no A ending at k in the result can have middle h>j: its last entry is x, and its first entry v cannot be y. The original word therefore had x and v, incomparable below wₕ, both before h, a B ending before k. Thus among A's with greatest end in the result, the greatest middle is j, and that end is k. This makes the reverse deterministic: choose greatest A end, then greatest A middle, and swap them (call this R). Starting at an A-avoider, all later forward states have an A and are admissible. Iterating R from the final B-avoider therefore reconstructs the unique initial A-avoider, proving the injection.

Conversely, for *any* admissible w with an A, choose its greatest A end k and then greatest middle j, writing y=wⱼ, x=wₖ and retrieving a first entry u=wᵢ. In v=R(w) the B at (i,j,k) has the least end and least middle at that end. In fact no earlier B existed in w; a new one at j with top x would have existed at j with top y in w. A new one with end h between j and k must use x as a bottom; the other bottom was already before h, giving an A in w with end k and middle h>j. Finally, a B in v at k with middle <j would already have occurred in w at j. Thus S(v)=w regardless of whether v is admissible. In particular v is admissible if and only if it has no A ending after k.

## 2. Equality on posets with neither obstruction

If P is induced-R₁-free, the strict lower ideal of any element is a weak order: incomparability together with equality is an equivalence relation there. Indeed, incomparability failing transitivity produces a two-element chain and an element incomparable to both, all below the ideal's top, exactly R₁. The equivalence classes are antichain levels in a total order. For clarity, two distinct classes are necessarily comparable in a consistent direction: if a<b for representatives a,b, an element a' of a's class cannot satisfy b<a' by transitivity, and likewise one can change the representative in b's class.

If P also excludes induced R₂, the collection of all those levels across all strict lower ideals is laminar: intersecting levels are nested. To see it, suppose C is a level below y and D a level below t with x∈C∩D, a∈C∖D and b∈D∖C. Since a ∥ x, a cannot be below t without being in D, nor above t since x<t; thus a ∥ t. Similarly b ∥ y. If a and b were comparable, a<t or b<y would follow. Also y<t forces C⊆D (every member of C is below t and shares x's level), and t<y forces D⊆C. These five elements thus induce R₂, a contradiction.

We show R preserves admissibility on this poset. Use w,v,x,y,u,j,k as in the final paragraph of Section 1. Suppose v has an A with indices p<q<r and r>k, and let z be its last entry. If neither p nor q moves, it existed in w. If q=j, the original larger top y would also have given A at j. If p=k, or if p=j and q>k, changing its first index to the original position of that same bottom gives A in w. The only other cases are as follows.

* **Top at q=k (entry y).** Its first bottom cannot be at p<j, for then w has this A with middle j. If p=j, the first bottom is x and z shares x's level below y. Then u and z are in the same level, so (u,y,z) is already A in w. If j<p<k, write b=wₚ. The elements b,z belong to a common level C below y, while u,x belong to a common level D below y. If C=D, again (u,y,z) is A in w. If D<C, then (u,b,x) is A in w ending at k with middle p>j. If C<D, then (b,x,z) is A in w ending after k. All three are impossible.
* **First bottom at p=j (entry x), with j<q<k.** Write t=w_q. Since x<t, u<t would give A (u,t,x) in w ending at k with middle q>j. Thus u is not below t. The level D of x below t contains z. The level C of x below y contains u. Laminarity and u∉D imply D⊂C, so u ∥ z, and (u,y,z) already gives A in w ending after k.

Thus no such later A exists and R preserves admissibility. Start at any B-avoider (automatically admissible) and apply R until there is no A. Each step strictly increases the same potential, so the process terminates. Section 1 shows each step is undone by S. Consequently every B-avoider is hit by the injection and the counts are equal.

## 3. A certificate of strictness

It suffices to find an admissible word w with A for which R(w) is not admissible. Start the forward algorithm S at w and let v be its terminal B-avoider. Every step on this route is reversed by R and every intermediate word remains admissible. If v were in the image of the injection, the reverse route from v would necessarily reach w, then apply R again because w still has A. That would arrive at a non-admissible state, impossible for a trajectory started at an A-avoider. Therefore v is not in the image.

A decreasing linear extension in the following constructions lists each greater element before each smaller element. We deliberately move one element earlier and two elements to the very end. All comparisons among the other entries before the final two follow the decreasing extension, so the only possible earlier bottom below an unmoved top in that prefix is the one element moved earlier. We also verify that this moved element has no earlier bottom below it.

## 4. Each forbidden subposet gives a strictness certificate in the whole poset

### Induced R₁

Use z<u<y and x<y with x∥u,z. Begin with a decreasing linear extension of P∖{u,x,z}. Insert u immediately before y and append x,z in that order. No element smaller than u precedes u (it would be below y). Within the prefix before x, only u can be an earlier bottom below a subsequent top, so no B ends in that prefix. No A can end at z: its middle must be before x because z ∥ x, and the only possible first bottom there is u, which is comparable to z. Hence the word is admissible; (u,y,x) is A, so the greatest A end is the position of x. The chosen greatest middle is some top T above u and x before x. Since z<u<T, after swapping T and x we get A (x,T,z) at the final z. Section 1 gives a B ending at the old x position after the swap, so the reversed word is not admissible.

### Induced R₂

Use the notation a,x,b,y,t for R₂ above. Begin by constructing a decreasing linear extension of P∖{a,x,b} with a prescribed prefix. The strict upset U={v:a<v} is an upset also in that set, and contains y but not t. Its subset V={v∈U:v≰y} is an upset there. List V first, then y (the greatest element of U∖V), then the rest of U, then all remaining entries; use decreasing linear extensions within each block. This is feasible because each new block is an upset in what then remains. Insert a immediately before y and append x,b in that order. All entries before inserted a are above a. In the prefix before x, only a can be an earlier bottom below a subsequent top, so no B ends there. No A ends at b: its middle must be before x because b ∥ x, and the only possible first bottom is a, but all common upper bounds of a and b occur in V before a, since b is not below y. Thus the word is admissible. It has A (a,y,x), and its greatest A end is the position of x. Its chosen top T must be above a and x, hence lies in U, before t. After swapping T and x, the entries (x,t,b) form A ending at the final b. As in the previous case, there is now a B ending at the old x position and admissibility fails.

Sections 2–4 establish the if-and-only-if strictness statement for all finite posets.

## Checks and novelty

The original source explicitly conjectures the R₁/R₂ classification and reports small computations. Deng's publicly linked note proves only the inequality; its greedy swap and potential argument are credited here. The candidate contribution is showing that the inverse is valid throughout the R₁/R₂-free class, and constructing an explicit non-image certificate in every larger poset inducing either obstruction. The author page, posted proof, and searches by both authors, forbidden subposets, and strictness did not reveal a published proof of the classification. This is a private draft, not a priority certification. Run `python3 check_poset_hill.py` for the exact small-poset count and reverse checks.
