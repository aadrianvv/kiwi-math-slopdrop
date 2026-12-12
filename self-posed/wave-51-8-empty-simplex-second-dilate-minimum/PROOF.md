> **ID:** `Wave 51.8` · **Category:** Self-Posed Follow-Up
> **Field:** Discrete geometry and tilings · **Source Year:** —
> **Target / Source:** [Self-posed research target](https://mathoverflow.net/q/503275)
> **Verification Status:** ⚙️ Computational checks bundled ([`checks/check-empty-simplex-second-dilate.py`](checks/check-empty-simplex-second-dilate.py)) · Lean 4 not started
> **Scope & Prior-Work Credit:** Self-posed refinement of MO 503275, whose accepted answer (S. A. Bîsceanu, Apr 2026) already gives $`\mathrm{Vol}_{\mathbb Z}(S)\ge1+h^*_2+h^*_{d-1}`$; new here are the extra $`\lceil(d-3)/2\rceil-1`$ (non-trivial only for $`d\ge6`$), its sharpness, and the minimum volume $`\lceil(d+1)/2\rceil`$ with its unique minimizer.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed and not yet Lean-verified.
> **Verification campaign (2026-12):** VERIFIED — [report](../../review/reports/wave-51-8.md)

---

# Minimum volume and a sharper second-dilation bound for empty simplices

**Conventions.** $`\mathrm{Vol}_{\mathbb Z}(S)=d!\,\mathrm{vol}(S)`$ (normalized volume); a lattice simplex is *empty* if its only lattice points are its vertices; $`h^*_j`$ are the coefficients of the $`h^*`$-polynomial ($`\sum_j h^*_j=\mathrm{Vol}_{\mathbb Z}(S)`$). Source question: [MO 503275](https://mathoverflow.net/q/503275) (30 Oct 2025): for an empty lattice $`n`$-simplex whose second dilate has an interior lattice point, "can anything more be said about the volume of $`S`$? Is there a better lower bound on the volume depending on $`n`$ and $`\#(2S\cap\mathbb Z^n)`$?"

**Theorem.** Take an empty lattice $`d`$-simplex $`S`$ of dimension $`d\ge3`$, and assume $`2S`$ has at least one interior lattice point. The minimum normalized volume is

```math
\min \mathrm{Vol}_{\mathbb Z}(S)=\left\lceil\frac{d+1}{2}\right\rceil,
```

with exactly one unimodular affine equivalence class at this minimum. For $`d\ge4`$, the stronger count-dependent inequality is

```math
\mathrm{Vol}_{\mathbb Z}(S)\ \ge\
|2S\cap\mathbb Z^d|-\binom{d+2}{2}
+|\mathrm{int}(2S)\cap\mathbb Z^d|
+\left\lceil\frac{d-3}{2}\right\rceil .
```

This bound is sharp in every $`d\ge4`$. It improves the [existing answer to MO503275](https://mathoverflow.net/questions/503275/volume-of-empty-lattice-simplices-and-number-of-integer-points-in-their-dilation/510439) by an additive $`\lceil(d-3)/2\rceil-1`$ at $`d\ge6`$. The original thread already has a valid response; this is a self-posed sharp refinement, not credited as an answer to a previously untouched question.

## Barycentric group and the intermediate heights

Write $`S=\mathrm{conv}(v_0,\dots,v_d)`$, and let $`W`$ be the matrix with columns $`(v_i,1)`$. The finite group

```math
G=W^{-1}\mathbb Z^{d+1}/\mathbb Z^{d+1}
```

has order $`V=|\det W|=\mathrm{Vol}_{\mathbb Z}(S)`$. Identify its elements with their unique representatives $`u\in[0,1)^{d+1}`$ and put $`h(u)=\sum u_i`$, an integer. The coefficient $`h_j^*(S)`$ counts the elements at height $`j`$ by the fundamental-parallelepiped formula; adding nonnegative integer vertex coefficients gives the denominator $`(1-z)^{d+1}`$. If $`u\ne0`$, then $`h(u)\ge2`$ by emptiness; also $`h(u)\le d-1`$, since a putative height $`d`$ requires all $`d+1`$ coordinates nonzero and then $`-u`$ has height 1. In general $`h(-u)=|\mathrm{supp}(u)|-h(u)`$ and $`h(u+v)\le h(u)+h(v)`$, by taking fractional parts coordinatewise.

An interior lattice point in $`2S`$ has all barycentric cone coefficients positive with sum 2. They must be less than 1: otherwise subtracting a vertex column leaves a nonvertex lattice point in $`S`$. Thus it is exactly a full-support height-2 element $`g`$. Its inverse has height $`d-1`$. Conversely, a height-$`(d-1)`$ element has full support, since support size at most $`d`$ would give its nonzero inverse height at most 1; therefore the inverse bijection shows that $`h^*_{d-1}=|\mathrm{int}(2S)\cap\mathbb Z^d|`$. The fundamental-parallelepiped formula and $`h^*_1=0`$ also give $`h^*_2=|2S\cap\mathbb Z^d|-\binom{d+2}{2}`$, as in the earlier answer.

Let $`m`$ be the order of $`g`$. In the sequence $`h(g),h(2g),\ldots,h((m-1)g)`$, truncate at the first height $`d-1`$ and start the truncated sequence at its last height 2 before that first maximum. Each increase is at most 2 by subadditivity. Before the maximum all heights after the starting position are in $`\{3,\ldots,d-2\}`$; there are at least $`\lceil(d-3)/2\rceil-1`$ such positions. They belong to different group elements because the multiples $`g,\ldots,(m-1)g`$ are distinct. Their contribution is disjoint from height 0, height 2 and height $`d-1`$ when $`d\ge4`$. Summing those contributions proves the improved inequality.

## Sharpness and the unique minimum

Each positive coordinate of the full-support height-2 element is an integer multiple of $`1/V`$, because the order of every element divides $`V`$. Thus $`2V\ge d+1`$. At $`q=\lceil(d+1)/2\rceil`$, the positive integer numerator vector has sum $`2q`$, so its coordinates are all 1 for odd $`d`$, and all 1 except one 2 for even $`d`$. There is a coordinate equal to 1, so that single element generates the whole group. Up to permutation of the vertices there is only one possible group.

To exhibit it, take the vertices

```math
0,\ e_1,\ldots,e_{d-1},\ (q-1,\ldots,q-1,q).
```

Its normalized volume is $`q`$. The group element whose last coordinate is $`1/q`$ has coordinates $`1/q`$ at all nonzero vertices, and $`1/q`$ at vertex 0 for odd $`d`$, or $`2/q`$ there for even $`d`$. All group elements are its multiples. At multiples $`1\le k<q`$, their heights are $`2k`$ in odd dimension, and $`2k-\lfloor 2k/q\rfloor`$ in even dimension. These increase strictly, from 2 to $`d-1`$, so there are no height-1 elements, $`S`$ is empty, and there is exactly one interior point of $`2S`$. For $`d\ge4`$, exactly one element is of each of the two endpoint heights, and substitution gives equality in the improved bound. For $`d=3`$ the endpoints coincide and the same volume argument gives the minimum $`q=2`$.

Finally, the group determines the simplex up to unimodular affine equivalence and permutations of vertices: the labeled group determines $`W^{-1}\mathbb Z^{d+1}`$ as its full preimage in $`\mathbb R^{d+1}`$. If this equals $`(W')^{-1}\mathbb Z^{d+1}`$, then $`W'W^{-1}`$ is an integral lattice automorphism preserving the last-coordinate height (both homogenized vertex matrices have final row all ones). Its restriction to height 1 is the required unimodular affine map. Thus the minimum is uniquely realized up to equivalence.

## Prior work and what is new

- The identities $`h^*_1=h^*_d=0`$, $`h^*_2=|2S\cap\mathbb Z^d|-\binom{d+2}{2}`$, $`h^*_{d-1}=|\mathrm{int}(2S)\cap\mathbb Z^d|`$ and the bound $`\mathrm{Vol}_{\mathbb Z}(S)\ge1+h^*_2+h^*_{d-1}`$ (for $`d\ge4`$) are the accepted [answer 510439](https://mathoverflow.net/a/510439) by Sergiu Alexandru Bîsceanu (19 Apr 2026), via Ehrhart–Macdonald reciprocity. For $`d=4,5`$ the inequality above coincides with it.
- The finite group of box points of a simplex with its height function is standard (e.g. Doolittle–Katthän–Nill–Santos, *Empty simplices of large width*, Forum Math. Sigma 13 (2025) e21; A. Stapledon, *Additive number theory and inequalities in Ehrhart theory*, IMRN 2016, 1497–1540, §3, which uses the same group for lattice-free simplices to derive many inequalities between $`h^*`$-coefficients, building on the inequalities of Hibi and Stanley).
- New here: the intermediate-height count along the cyclic subgroup of the height-2 interior element (the extra $`\lceil(d-3)/2\rceil-1`$), its sharpness in every $`d\ge4`$, and the minimum volume $`\lceil(d+1)/2\rceil`$ with a unique minimizer. Searches recorded in the review report found none of these stated earlier; this is a negative search result, not a priority certificate.

## Reproducibility

`python3 checks/check-empty-simplex-second-dilate.py` (standard library, < 1 s) builds the cyclic group of the minimizing simplex for $`3\le d\le100`$ from its generator numerators, checks there are no height-1 elements, exactly one element of height 2 and of height $`d-1`$, and equality in the improved bound. Expected output: `Checked all dimensions 3–100: empty, second-dilate interior, and sharp volume.` The proof does not depend on it (`computation_role: SANITY-ONLY`); that the displayed vertices realize this group is checked in the text.

## Prior and scope (original wording)

The initial binomial coefficient identity is already in the MathOverflow answer; the barycentric group formalism is standard (e.g. [Empty simplices of large width](https://doi.org/10.1017/fms.2024.131), group method). The intermediate-height bound, the sharp family and the unique minimum are the contributions here. A search by the exact MathOverflow identifier, volume/minimum/second dilate and group phrases found no same prior theorem in the sources or public proof repository checked. The attached arithmetic replay checks the family up to $`d=100`$, not the all-dimensional proof. We do not claim a sharp minimum for every pair of prescribed second-dilation counts.
