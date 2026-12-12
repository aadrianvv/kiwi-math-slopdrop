> **ID:** `Wave 38.1` · **Category:** Result on Externally Posed Problem
> **Field:** Algebra and coding · **Source Year:** 2026
> **Target / Source:** [MathOverflow 513835](https://mathoverflow.net/q/513835)
> **Verification Status:** 🟡 Partial Lean 4 coverage of this entry. Kernel-checked 155-element negative answer and hybrid 1,210-element companion; the asymptotic family is not formalized. [Lean scope and replay](../../../formalization/SCOPES.md).
> **Parallel Work Notice:** Parallel independent work with FlareZ123/sniper (Dec 8, 2026; our private draft dated Dec 7). No claim of first public disclosure.
> **Scope & Prior-Work Credit:** [Parallel with FlareZ123/sniper, Dec 8 2026] Private draft dated Dec 7; same negative and sublinear conclusion on MO 513835 (distinguishes private record/smaller witness from priority or optimality).
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-38-1.md)

---

# A finite commutative medial magma with no large row matching

**Theorem.** There is an explicit 1,210-element commutative medial magma in which, for every two distinct rows a,b, the matching between arguments x and y with ax=by has size at most 602, **even allowing the two arguments excluded by the source**. This disproves the proposed lower bound floor((1210−1)/2)=604 in [Wiesner, MathOverflow 513835](https://mathoverflow.net/questions/513835/conjecture-on-finite-medial-entropic-magmas). The construction gives arbitrarily large examples whose maximum row-matching fraction tends to zero. It does not refute the separate associative/semigroup or union-closed versions.

## Construction

Let S be the set of 3-dimensional linear subspaces of F_q^5, and P the set of 1-dimensional subspaces. Every distinct a,b in S meet in dimension at least one and at most two. Fix an injection i:P→S, write T=i(P), choose t0∈T, and order the points of P. Define a commutative operation:
- If a,b∈T, set a*b=t0.
- Otherwise take the least point p lying in a∩b and set a*b=i(p). This includes a=b, for which a∩a=a.

All products lie in T, and every product of two elements of T is t0. Both sides of the medial identity (ab)(xy)=(ax)(by) are therefore t0. Choosing lexicographic coordinates and bases gives a fully specified example; the bound does not depend on these choices.

## Every matching is small

First consider the unmodified operation that always uses the least point of a∩b. For distinct a,b, put W=a∩b. An output appearing in both rows corresponds to a point of W. Therefore each argument x assigned on the a-side of a matching satisfies x∩W≠{0}; its choices cannot repeat in a matching. This bounds the whole common-output matching by the number of 3-spaces meeting W.

Changing entries of T×T can increase the common-output matching size by at most |T|, not twice that number: for any output t, the maximum matching using t is the minimum of the two row multiplicities of t, and these maxima add over outputs. For t≠t0 neither row multiplicity increases, while for t0 each multiplicity increases by at most |T|. The source's exclusions can only decrease the matching number.

For q=3 there are 121 points, 130 distinct 3-spaces through a fixed point, 13 through a fixed 2-space, and 1,210 3-spaces in all. These counts follow by fixing a subspace and counting in the quotient: e.g. 3-spaces through a point are 2-spaces in F_3^4, counted as (3^4−1)(3^4−3)/((3^2−1)(3^2−3))=130. A 2-space has four points. In the union of their four families of 3-spaces, all pairwise and higher intersections equal the same family of 13 3-spaces containing the 2-space. The union thus has size 4·130−3·13=481. If dim W=1 the bound is only 130. In all cases the modified operation's matching number is at most 481+121=602, as required.

In general let N=|S|, v=|P|, s=q²+q+1 be the number of points in a member of S, and M the number of 3-spaces through a point. Incidence counting gives M/N=s/v, and the crude bound on the same maximum is (q+1)M+v. Here v∼q⁴, N∼q⁶, s∼q², so the ratio is O(1/q) as q tends to infinity over prime powers. The q=3 argument uses the tighter pencil count, rather than only the union bound.

## Prior work and what is new

**Source.** F. Wiesner, MathOverflow 513835 (2 August 2026): for a finite magma $S$ and $a\ne b$, $r_S(a,b)$ is the largest matching of pairs $(x_i,y_i)$ with distinct $x_i$, distinct $y_i$, $x_i\ne b$, $y_i\ne a$ and $ax_i=by_i$; the conjecture is $r(S)=\max_{a\ne b}r_S(a,b)\ge\lfloor(n-1)/2\rfloor$ for every commutative medial magma of order $n$ (verified there by SAT for $n\le6$, proved for $n=3,4$). As of 2026-12-11 the question has no answer. The companion versions (semigroups, MO 480381/504069; commutative self-distributive magmas, MO 513823; posets, MO 513565) are separate questions. The subspace counts are standard Gaussian-binomial counts. Parallel independent work is recorded in the header; it could not be inspected in the 2026-12 review.

**What is new here:** explicit commutative medial magmas refuting the conjecture (155 and 1,210 elements, the former kernel-checked in Lean) and an infinite family with $r(S)/|S|\to0$.

Exact-identifier/title, author/variant, and public GitHub/Lean checks did not locate a prior matching counterexample; there are separate source questions for semigroups and the self-distributive condition. The result uses the deliberately weaker medial hypothesis and does not transfer to those settings. The accompanying exact script instantiates q=3 and independently computes the full histogram-based row matching maximum, with and without the source's excluded cross entries.

For the exact lexicographic script example with q=3, the actual
unrestricted maximum is 484; the source's excluded cross entries
reduce it to 483. Commutativity gives the same output in the two
excluded entries, so their removal decreases the total sum of the
minima by exactly one for every distinct pair.

## Smaller 155-element certificate

There also is a 155-element counterexample using F_2^5. Order the 3-spaces by their 31-bit incidence masks on nonzero binary vectors. The output alphabet is the first 31 of the 35 spaces through the point 1, in that order. On pairs in this output alphabet use its first element, as above. Else choose a point in the intersection, excluding point 1 when another choice exists. A fixed certificate of these choices is included. It is generated by Python's seeded Random(0) choosing from the sorted option lists, but the result needs no assumptions about randomness: the exact script checks every table entry, the fixed product on output-by-output pairs, and the histogram matching number for every distinct pair. The unrestricted maximum is 77, hence the maximum after the two exclusions is 76, below the conjectured 77. The 1,210-element example and the infinite-family result have an entirely analytic proof independent of computation.

## Reproducibility

The 1,210-element bound 602 and the asymptotic family are proved by hand; the
155-element certificate is a finite check (THEOREM-CRITICAL for that example, and
kernel-checked in Lean: `formalization/KiwiLean/Wave38_1Finite.lean`,
`finite_counterexample`). The Lean file `Wave38_1.lean` proves the 1,210-element
conclusion from the script's finite premises (symmetry, range, constant T×T
subtable, overlap ≤ 484). Standard library only:

```
python3 checks/medial_magma_matching.py      # q=3 by default, about 1-3 s
python3 checks/medial_magma_q2.py            # reads checks/medial_magma_q2_colors.txt, < 1 s
```

Expected output:

```
q=3; elements=1210; output alphabet=121; unrestricted maximum=484; source maximum=483
Explicit 155-element certificate; unrestricted maximum 77 source maximum 76
```

`python3 checks/medial_magma_matching.py 2` runs the least-point construction over
F₂ and prints unrestricted maximum 93 (source maximum 92), which is **not** below
77; that is why the 155-element example uses the separate certificate.
