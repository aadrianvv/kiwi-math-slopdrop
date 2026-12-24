> **ID:** `Wave 10.6` · **Category:** Requested Proof, Bijection or Algorithm
> **Field:** Posets, set systems and topology · **Source Year:** 2016
> **Target / Source:** [Thomassé, Barbados 2016 problem list, #26](https://web.math.princeton.edu/~pds/barbados2016/openproblems.html)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/replay_unique_disjointness.py`](checks/replay_unique_disjointness.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Inequality is prior (unique-disjointness literature); retained contribution is the requested noninductive tensor-derivative proof.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.

> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-10-6.md)
---

# A noninductive proof of the unique-disjointness rectangle bound

Draft answer to [Thomassé, Barbados 2016, Problem 26](https://web.math.princeton.edu/~pds/barbados2016/openproblems.html): given more than 2^n distinct ordered disjoint pairs (A_i,B_i) of subsets of [n], prove **without induction** that some cross intersection A_i ∩ B_j has size one. Distinctness is implicit and necessary if the printed input is read as a list.

The numerical bound is **prior**: [Kaibel–Weltge](https://arxiv.org/abs/1307.3543) prove the exact rectangle lemma by induction, and [Girão–Snyder](https://arxiv.org/abs/1706.06994) give a more general bound on disjoint pairs for cross-$`t`$-avoiding families, also by induction. *(Verification campaign: this reference was previously attributed to "Frankl–Kupavskii"; arXiv:1706.06994 is A. Girão and R. Snyder, "Disjoint pairs in set systems with restricted intersection".)* The contribution here is a first-derivative proof for the explicitly requested noninductive scope, in fact for a stronger condition and with a linear-independence conclusion. Searches for a noninductive proof, this subcube result, and a linear algebra proof did not locate the same method. Priority is not certified.

**Theorem.** A family of distinct faces (axis-aligned subcubes) of the Boolean cube, no two of which have minimum Hamming distance one, has linearly independent indicator functions on the cube. Hence it has at most 2^n faces.

Given an ordered pair (A,B), fix the cube coordinates in A to 1, those in B to 0, and leave the others free. The minimum distance between the subcubes of (A,B) and (A',B') is |A∩B'|+|A'∩B|. Total distance one would force one of the forbidden cross intersections. Thus the theorem proves the source claim. More than 2^n would contradict the dimension of all real functions on the cube. All subcubes containing one fixed vertex attain equality, including examples which obey the source's stronger oriented restrictions.

## Proof of the theorem

Let a face be a word in the alphabet {*,+,−}; the latter two symbols fix that coordinate to 1 or 0, respectively. Use coordinate vectors

```math
v_*(t)=(1,0),\qquad v_+(t)=(1,\sqrt{t}),\qquad v_-(t)=(1,-\sqrt{t})
```

for t>0. For a face F let V_F(t_1,...,t_n) be the tensor product of its n coordinate vectors. Let c=(c_F) be any coefficient vector with sum_F c_F V_F(1,...,1)=0. We prove that the kernel of this linear map is invariant under every diagonal projector P_(i,a) which keeps exactly the coefficients of faces bearing symbol a at coordinate i.

At t_i=1, with all other t_j kept at 1, the differentiable nonnegative function

```math
\|\sum_F c_F V_F(1,...,t_i,...,1)\|^2
```

takes its minimum 0. Its first derivative is zero. In the tensor Gram expansion the derivative of the coordinate-i factor is +1 for (+,+) or (−,−), −1 for opposite signs, and 0 if either sign is *. But in an opposite-sign term the two faces disagree in at least one other fixed coordinate: otherwise their minimum distance would be exactly one. At that other coordinate the two vectors are orthogonal. Thus all the negative contributions vanish, and the zero derivative is exactly

```math
\Bigl\|\sum_{F:\,F_i=+} c_F \bigotimes_{j\ne i} v_{F_j}(1)\Bigr\|^2 + \Bigl\|\sum_{F:\,F_i=-} c_F \bigotimes_{j\ne i} v_{F_j}(1)\Bigr\|^2.
```

Both terms are zero. Putting the common coordinate-i vector back shows that P_(i,+) and P_(i,−) preserve the kernel; so does their complement P_(i,*). This holds for every i at the same n; no induction on dimension or on a family is used. Their product over the coordinates of a fixed face F is the projector keeping only c_F. Thus c_F V_F=0, forcing c_F=0 as V_F≠0. The tensor vectors are independent.

Finally, map v_+(1),v_−(1) to the corresponding two coordinate indicator functions (an invertible 2-by-2 linear change of basis). The vector v_*(1) maps to half the constant indicator; multiply each tensor by 2 once per free coordinate to obtain the exact unscaled subcube indicator. Invertible changes and nonzero column scalings preserve linear independence.

## Optional stronger interpretation

The theorem's hypothesis permits pairs whose directed cross intersections both equal one, provided the total distance is two. The requested theorem excludes these pairs, so this is not just a rephrasing of an inductive proof. Linear independence also gives Hall's condition for assigning one distinct Boolean vertex to each subcube: the rank of the indicator vectors in a subfamily cannot exceed the number of vertices in its union. A system of distinct representatives can therefore be obtained by bipartite matching.

## Prior work and what is new (verification campaign)

- **Source.** S. Thomassé, [Open problems of the Barbados Graph Theory Workshop 2016](https://web.math.princeton.edu/~pds/barbados2016/openproblems.html), problem 26: "Given $`2^n+1`$ pairs $`(A_i,B_i)`$ with $`A_i\cap B_i=\varnothing`$ and $`A_i,B_i\subseteq[n]`$, can you prove without using induction that $`\exists\, i,j: |A_i\cap B_j|=1`$?"
- **The inequality.** V. Kaibel and S. Weltge, *A short proof that the extension complexity of the correlation polytope grows exponentially*, Discrete Comput. Geom. 53 (2015) 396–401, [arXiv:1307.3543](https://arxiv.org/abs/1307.3543), prove by induction on $`n`$ that a set of disjoint pairs with $`|a\cap b'|\ne1`$ for all distinct members has at most $`2^n`$ elements. Their induction also works verbatim under the weaker hypothesis used here (no two members at total distance $`|a\cap b'|+|a'\cap b|=1`$): the two pairs excluded in their key step are at distance exactly one, and deleting the element $`n`$ from pairs with $`n\notin b`$ does not change distances. So the counting bound under the subcube hypothesis is not new. The same induction is reviewed and generalized to psd rank by H. Fawzi and P. A. Parrilo, [arXiv:1311.2571](https://arxiv.org/abs/1311.2571), §2.2.
- **What this note adds.** The requested noninductive proof (a first-derivative argument on tensor Gram matrices) and the stronger conclusion that the subcube indicators are linearly independent. No earlier noninductive proof, and no statement of the linear independence, was found.

## Reproducibility

The proof does not depend on computation. [`checks/replay_unique_disjointness.py`](checks/replay_unique_disjointness.py) (SANITY-ONLY) enumerates, for $`n\le4`$, every maximal family of subcubes with no two at distance exactly one (Bron–Kerbosch on the $`3^n`$ faces) and checks linear independence of the indicator vectors modulo 101, which implies independence over $`\mathbb Q`$. Command: `python3 checks/replay_unique_disjointness.py` (standard library); expected output lines `1 2 2`, `2 6 4`, `3 42 8`, `4 1566 16` (n, number of maximal families, largest size $`=2^n`$); under 1 s.
