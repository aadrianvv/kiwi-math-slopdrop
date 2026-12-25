> **ID:** `Wave 14.4` · **Category:** Result on Externally Posed Problem
> **Field:** Posets, set systems and topology · **Source Year:** 2020
> **Target / Source:** [Novik–Zheng (2020/2022), New families of highly neighborly centrally symmetric spheres, §9 Problem 9.1 (arXiv:2005.01155)](https://arxiv.org/abs/2005.01155)
> **Verification Status:** ✅ Ranked claim checked in Lean 4 · [exact scope and replay](../../../formalization/SCOPES.md)
> **Scope & Prior-Work Credit:** Specific to Novik–Zheng’s remaining centrally symmetric Lambda spheres (with cross-polytope exception), not arbitrary centrally symmetric spheres. The method (3-term Plücker sign certificates avoiding the deleted balls, then descent through NZ Prop. 4.1 face links) is Pfeifle’s proof for the Δ family (arXiv:2012.11500, Thms. 5.11–5.14); Λ³₅ ≅ Δ³₅ and Λ³₆ ≅ Δ³₆ (Novik–Zheng §5) were already covered by Pfeifle. New: the Λ certificates and the classification of all Λᵈₙ.
> **Epistemic Status:** Proposed AI-assisted proof (GPT-6.2 / Dot), pre-release literature-screened, not peer-reviewed. Lean proves the two retention tests directly from the facet recurrence.
> **Verification campaign (2026-12):** VERIFIED — [report](../../../review/reports/wave-14-4.md)

---

# The Novik–Zheng Λ spheres are nonpolytopal beyond the initial cross-polytope

**Published result question.** [Novik and Zheng, *New families of highly neighborly centrally symmetric spheres*, §9 Problem 9.1](https://arxiv.org/abs/2005.01155) (2020 preprint/2022 publication). The authors report the first part (their Δ family) as settled by Pfeifle, and leave the Λ family open. [Pfeifle's paper](https://arxiv.org/abs/2012.11500), Remark 5.15, suggests applying realizability certificates to other families but does not give a Λ certificate. The claim here is the classification of the **Λ** family, not a new method for general nonrealizability, and not a new solution for Δ. Focused searches found no earlier proof for the Λ family; priority remains provisional.

## Statement

**Source question.** Novik–Zheng, arXiv:2005.01155v2, §9, verbatim:

> **Problem 9.1.** According to a result of McMullen and Shephard [13], for d ≥ 3, a cs combinatorial d-sphere that is cs-⌈d/2⌉-neighborly and has more than 2(d + 2) vertices cannot be realized as the boundary complex of a centrally symmetric polytope. Which of the cs spheres $`\Delta^d_n`$, where d ≥ 3 and n ≥ d + 2, are realizable as the boundary complexes of non-cs polytopes? What about $`\Lambda^d_n`$?
>
> While this paper was under review, the first question in Problem 9.1 has been completely resolved by Pfeifle [21] (see also later work [3]) who proved that for all d ≥ 3 and n ≥ d + 2 (including n = d + 2), the complex $`\Delta^d_n`$ is not realizable as the boundary complex of a polytope. The second question remains open.

**Setup and notation (Novik–Zheng, Definitions 2.6 and 4.1).** Vertex sets are $`V_n=\{\pm1,\dots,\pm n\}`$. For $`d\ge1`$, $`n\ge d+1`$ and $`i\le\lceil d/2\rceil`$ the complexes $`\Delta^d_n`$ (a cs combinatorial $`d`$-sphere on $`V_n`$) and balls $`B^{d,i}_n`$ are defined recursively: $`\Delta^1_n`$ is the $`2n`$-cycle $`(1,2,\dots,n,-1,\dots,-n,1)`$; $`\Delta^d_{d+1}`$ is the boundary of the $`(d+1)`$-cross-polytope on $`V_{d+1}`$; $`B^{d,j}_n=\emptyset`$ for $`j<0`$, $`B^{1,0}_n=\{\{-1,n\}\}`$, $`B^{2k-1,k}_n=\Delta^{2k-1}_n\setminus B^{2k-1,k-1}_n`$, and otherwise
```math
B^{d,i}_n=\bigl(B^{d-1,i}_{n-1}*n\bigr)\cup\bigl((-B^{d-1,i-1}_{n-1})*(-n)\bigr);
```
finally $`\Delta^d_{n+1}`$ is obtained from $`\Delta^d_n`$ by replacing $`\pm B^{d,\lceil d/2\rceil-1}_n`$ with $`\pm\bigl(\partial B^{d,\lceil d/2\rceil-1}_n*(n+1)\bigr)`$ (signs matched). Definition 4.1: for $`d\ge1`$, $`n\ge d+1`$,
```math
\Lambda^d_n=\mathrm{lk}\bigl(\{1,2\},\Delta^{d+2}_{n+2}\bigr),
```
a cs, cs-$`\lceil d/2\rceil`$-neighborly combinatorial $`d`$-sphere on $`W_n=\{\pm3,\dots,\pm(n+2)\}`$ (Novik–Zheng, Theorem 4.2 and Lemma 5.3(2)). "Polytopal" means: there is a convex $`(d+1)`$-polytope whose boundary complex is isomorphic to $`\Lambda^d_n`$ (such a polytope is necessarily simplicial).

## Theorem

For every $`d\ge3`$ and $`n\ge d+2`$, the sphere $`\Lambda^d_n`$ is not the boundary complex of any convex polytope, with or without central symmetry. At the initial parameter $`n=d+1`$, it is the boundary of the $`(d+1)`$-cross-polytope. Dimensions 1 and 2, outside the question, are polytopal by the polygon case and Steinitz.

This is exactly the parameter range $`d\ge3`$, $`n\ge d+2`$ of Problem 9.1, so it answers the second question there: no member of the range is polytopal.

The proof uses two exact finite certificates and structural reductions covering all remaining parameters. The certificates are lists of sign consequences of the three-term Grassmann–Plücker relations, not failed numerical realization searches.

### The two certificates

Use the source's labels ±1,…,±(n+2) on $`\Delta^{d+2}_{n+2}`$ and write $`\Lambda^d_n=\mathrm{lk}(\{1,2\},\Delta^{d+2}_{n+2})`$; this preserves the original labels starting at ±3. From Definition 2.6 reconstruct $`\Lambda^3_5,\Lambda^3_6`$ and $`\Lambda^4_6,\Lambda^4_7`$ by the facet-list recursion. In each relevant dimension, mark the facets of the first of these two spheres that are also facets of the second. There are 16 retained facets out of 30 for (d,n)=(3,5) and 44 out of 60 for (4,6).

Suppose a realization as the boundary of a $`(d+1)`$-polytope exists. For a bracket with $`d+2`$ distinct entries, use the determinant of their homogeneous vectors in $`\mathbb R^{d+2}`$, in that order. If its first $`d+1`$ entries are an oriented facet, the sign of the bracket is nonzero and the same for every last entry not on that facet. This follows from the supporting hyperplane: all other vertices are strictly on its interior side. With coherent orientations of all facets, the side convention is the same globally (choose ambient orientation accordingly). Canonicalize a bracket by sorting its entries, multiplying by the permutation sign. The base orientations used by the verifier come from the sphere's fundamental chain: give its lexicographically first facet coefficient +1 and propagate opposite induced signs across all ridges. Reversing the global convention does not affect a product of two brackets.

*Proof of the coherence claim (added in the verification campaign).* Let $`x_v\in\mathbb R^{d+1}`$ be the vertex positions, $`\hat x_v=(1,x_v)`$, and $`[v_1\cdots v_{d+2}]=\det(\hat x_{v_1},\dots,\hat x_{v_{d+2}})`$. Let $`c(F)\in\{\pm1\}`$ be the fundamental-cycle coefficients on sorted facets, i.e. $`\sum_F c(F)\,\partial F=0`$ with $`\partial(u_0<\dots<u_d)=\sum_i(-1)^i(u_0,\dots,\widehat{u_i},\dots,u_d)`$. For a sorted facet $`F`$, $`v\mapsto[F\,v]`$ is a nonzero affine function of $`x_v`$ vanishing exactly on $`\mathrm{aff}\,F`$, so it has one strict sign $`s(F)`$ on all vertices $`v\notin F`$. Let $`F=R\cup\{x\}`$, $`G=R\cup\{y\}`$ share the ridge $`R`$ (written sorted), with $`x`$ in position $`i`$ of sorted $`F`$ and $`y`$ in position $`j`$ of sorted $`G`$ (0-based). The cycle condition at $`R`$ is $`c(F)(-1)^i+c(G)(-1)^j=0`$. Moving $`x`$ (resp. $`y`$) to the last facet slot gives $`[F\,y]=(-1)^{d-i}[R\,x\,y]`$ and $`[G\,x]=(-1)^{d-j}[R\,y\,x]=-(-1)^{d-j}[R\,x\,y]`$, so $`s(F)s(G)=-(-1)^{i+j}=c(F)c(G)`$. Hence $`s(F)c(F)=s(G)c(G)`$ for adjacent facets, and since the boundary complex is strongly connected, $`s\cdot c\equiv\varepsilon`$ is a global constant. Consequently the canonical (sorted) bracket of $`F\cup\{v\}`$ has sign $`\varepsilon\,c(F)\,\mathrm{sgn}(F,v)`$, where $`\mathrm{sgn}(F,v)`$ is the sign of the sorting permutation of the tuple $`(F,v)`$; this is exactly the premise recorded by the verifiers (with $`\varepsilon`$ the unknown global sign, represented by the reference symbol).

For sorted common entries I of cardinality d and four other entries $`a<b<c<e`$, use the exact identity

```math
[Iab][Ice]-[Iac][Ibe]+[Iae][Ibc]=0.
```

If two signed terms have identical strictly nonzero signs, the third is strictly of opposite sign. Each inference can therefore be encoded as a relation “the two canonical bracket signs agree / disagree.” Such relations are closed under composition along a path. No assumption of a uniform oriented matroid is used: a sign is propagated only when strict nonzero follows from a facet or a forced strict product. If all three terms are known and have the same strict sign, the bracket data cannot come from a realization.

The two finite lists are in **checks/LAMBDA-CERTIFICATES.json**. Both begin with oriented facet signs from **only the retained facets**. Each facet record gives an increasing facet tuple and last entry; each relation record gives canonical bracket pairs with their signed coefficients and the index of the forced pair. The terminal record is the sign contradiction. The lists contain 54 facet premises and 37 relation steps in dimension 3, 107 facet premises and 55 relation steps in dimension 4 (including their final steps). The independent checker **checks/replay_lambda_certificates.py** reconstructs the base spheres, checks facet retention and orientations, confirms each tuple of bracket monomials is a genuine relation with the stated signs, and checks each proof step by signed paths without rerunning the discovery search. Replays use only Python integer logic and the facet recurrence. Both certificates passed (91 and 162 total records respectively). The unpruned discovery code and proof slicer are separately retained.

### Propagation to all n in dimensions 3 and 4

When going from $`\Delta^D_M`$ to $`\Delta^D_{M+1}`$ in Definition 2.6, all removed top-dimensional facets are in the ball or its antipode and contain a vertex of absolute label M, by the ball recursion (each facet of the relevant ball is coned at $`M`$ or $`-M`$). Passing to the link of $`\{1,2\}`$ does not change this property. In each base certificate all used facets survive the first growth step by the exact checked retention. They then survive every subsequent step, since all their labels have absolute value at most the initial M. Their relative orientations are preserved: replacing an oriented ball by the cone over its boundary extends the same oriented fundamental chain on unchanged facets (orient the replacement to have that boundary). This applies to both replacements in the link; alternatively use the edge-link orientations induced from the fundamental chain of the ambient sphere. The vertices used in every bracket are present in all larger n. Thus the same sign certificates rule out every larger $`\Lambda^3_n`$ and $`\Lambda^4_n`$.

*Details (added in the verification campaign).* (i) For $`D\ge2`$ and $`i=\lceil D/2\rceil-1`$ the top-level case of Definition 2.6 is the cone formula (the exceptional clause $`B^{2k-1,k}`$ needs $`i=\lceil D/2\rceil`$), so every facet of $`\pm B^{D,i}_M`$ contains $`M`$ or $`-M`$; these are the only facets of $`\Delta^D_M`$ deleted in passing to $`\Delta^D_{M+1}`$. A retained facet $`G`$ of $`\Lambda^d_n`$ (i.e. $`G\in\Lambda^d_n\cap\Lambda^d_{n+1}`$) has all labels of absolute value $`\le n+2`$, so $`G\cup\{1,2\}`$ is never deleted at a later step $`M\ge n+3`$. (ii) If $`z=z_0+z_B+z_{-B}`$ is the fundamental cycle of $`\Delta^D_M`$, split along $`\pm B`$, then $`\partial z_B`$ has coefficients $`\pm1`$ on the ridges of $`\partial B`$ ($`B`$ is a ball), and the cone $`c_B=\pm(\partial z_B)*(M+1)`$ with the sign making $`\partial c_B=\partial z_B`$ (similarly for $`-B`$) gives a cycle $`z_0+c_B+c_{-B}`$ of $`\Delta^D_{M+1}`$ with coefficients $`\pm1`$ on every facet. On a strongly connected pseudomanifold such a cycle is $`\pm`$ the fundamental cycle, so the coefficients of surviving facets keep their relative signs. (iii) The orientation of a link induced by $`z`$ is $`c_{\mathrm{lk}}(G)=c(G\cup\{1,2\})`$: moving the entries $`1,2`$ to the front of the sorted tuple passes both over the same negative labels, an even permutation. So the relative orientations of all premise facets are the same in every $`\Lambda^d_m`$, $`m\ge n`$.

### Propagation to higher dimensions

Novik–Zheng [Highly neighborly centrally symmetric spheres, Proposition 4.1](https://doi.org/10.1016/j.aim.2020.107238) gives the last-edge link in odd-dimensional Δ as the member with dimension and index each reduced by 2, and the last-triangle link in even-dimensional Δ as the member with each reduced by 3. These faces avoid $`\{1,2\}`$, and taking the two nested links commutes. Therefore, for odd d≥5 the last edge of $`\Lambda^d_n`$ has link $`\Lambda^{d-2}_{n-2}`$, and for even d≥6 the last triangle has link $`\Lambda^{d-3}_{n-3}`$. Both reductions preserve $`n-d`$. By induction every parameter in the stated range reaches an already excluded 3- or 4-dimensional member. In a simplicial convex polytope every simplicial face link is a polytopal sphere (the boundary of the face figure), so those links obstruct the original sphere.

*Exact form of the cited identity and its hypotheses (verification campaign).* Novik–Zheng, *Highly neighborly centrally symmetric spheres*, Adv. Math. 370 (2020) 107238 (arXiv:1907.06115), Proposition 4.1: for all $`k\ge2`$ and $`n\ge2k-1`$,
```math
\mathrm{lk}(\{n,n+1\},\Delta^{2k-1}_{n+1})=\Delta^{2k-3}_{n-1}=\mathrm{lk}(\{n,n+1,n+2\},\Delta^{2k}_{n+2}).
```
For odd $`d\ge5`$ apply the first equality with $`2k-1=d+2`$ and $`n+1`$ in place of $`n`$ (hypothesis $`n+1\ge d+2`$, i.e. $`n\ge d+1`$): $`\mathrm{lk}(\{n+1,n+2\},\Delta^{d+2}_{n+2})=\Delta^d_n`$. For even $`d\ge6`$ apply the second with $`2k=d+2`$ (hypothesis $`n\ge d+1`$): $`\mathrm{lk}(\{n,n+1,n+2\},\Delta^{d+2}_{n+2})=\Delta^{d-1}_{n-1}`$. Since $`\{1,2\}`$ is disjoint from these faces, $`\mathrm{lk}(A,\mathrm{lk}(B,K))=\mathrm{lk}(A\cup B,K)`$ gives $`\mathrm{lk}(\{n+1,n+2\},\Lambda^d_n)=\mathrm{lk}(\{1,2\},\Delta^d_n)=\Lambda^{d-2}_{n-2}`$ and $`\mathrm{lk}(\{n,n+1,n+2\},\Lambda^d_n)=\Lambda^{d-3}_{n-3}`$ (nonempty, so these sets are faces). Odd $`d\ge5`$ descends by steps of 2 to $`d=3`$; even $`d\ge6`$ goes to the odd dimension $`d-3\ge3`$ and then to $`3`$; $`d=4`$ is the second base case. The difference $`n-d\ge2`$ is preserved throughout.

Finally at $`n=d+1`$ the ambient $`\Delta^{d+2}_{d+3}`$ is the initial cross-polytope boundary of its dimension, and the link of $`\{1,2\}`$ is again a cross-polytope boundary. This also establishes the claimed boundary case and checks the direction of the inequalities in the classification.

## Prior work and what is new

- **Problem and objects.** Novik–Zheng, *New families of highly neighborly centrally symmetric spheres*, arXiv:2005.01155 (Problem 9.1; Definitions 2.6, 4.1; Theorem 4.2; Lemma 5.3). The $`\Delta^d_n`$ are from Novik–Zheng, Adv. Math. 370 (2020) 107238 (arXiv:1907.06115); for $`d=3`$ they are Jockusch's spheres (J. Combin. Theory Ser. A 72 (1995)).
- **Method.** The certificates are the positive Plücker certificates of Pfeifle, *Positive Plücker tree certificates for non-realizability*, arXiv:2012.11500 (§§3–4; Example 1.1 shows the facet-sign premise). The two structural devices used here are also Pfeifle's: a certificate that uses no facet of the deleted balls $`\pm B`$ "survives the inductive construction" (proof of Theorem 5.13, $`\Delta^4_7`$), and the descent to dimensions 3 and 4 through the face links of Novik–Zheng 2020, Proposition 4.1 (Theorem 5.14, credited there to H. Zheng). Pfeifle's Remark 5.15 proposes exactly this check for the other Novik–Zheng families. Linear-programming certificates for $`\Delta^3_n`$ were also given by Gouveia–Macchia–Wiebe, arXiv:2109.15247.
- **Already known members of the Λ family.** Novik–Zheng (§5, after Theorem 5.7) note that $`\Lambda^3_n\cong\Delta^3_n`$ for $`n\le6`$; hence $`\Lambda^3_5`$ and $`\Lambda^3_6`$ were already non-polytopal by Pfeifle's Theorem 5.14.
- **What this writeup adds.** Explicit finite sign certificates for $`\Lambda^3_5`$ and $`\Lambda^4_6`$ that use only facets retained in $`\Lambda^3_6`$ and $`\Lambda^4_7`$, and with them the statement that no $`\Lambda^d_n`$ with $`d\ge3`$, $`n\ge d+2`$ is polytopal — the second question of Problem 9.1, recorded as open in arXiv:2005.01155v2 (January 2022). Searches of arXiv (full-text and abstract), the citing literature of arXiv:2005.01155 and arXiv:2012.11500, and the web (December 2026) found no earlier treatment of the Λ family; this is a negative search result, not a priority certificate.

## Reproducibility

The original written proof's base cases $`\Lambda^3_5`$ and $`\Lambda^4_6`$ rest on the finite certificates in `checks/LAMBDA-CERTIFICATES.json`; checking them is **THEOREM-CRITICAL for that written proof only** and is done by `checks/replay_lambda_certificates.py` and, independently, by `checks/independent_certificate_check.py` (added in the verification campaign). Everything else in the proof (retention under the recursion, link descent) is proved in the text; the finite link-identity and retention checks in the scripts are **SANITY-ONLY**. Commands, expected output and runtimes: [`checks/REPLAY.md`](checks/REPLAY.md).

## Lean ranked closure

[`wave14_4_ranked_closure`](../../../formalization/KiwiLean/Wave14_4Closure.lean)
proves the complete classification for the actual `lambdaFacets d n`: a genuine
convex-boundary realization exists exactly when `n=d+1` (for `d≥3`), and no later
member has even an affine facet realization with strictly exposing hyperplanes.
The initial cross-polytope construction, retention, link descent, and finite sign
certificates are local Lean proofs, with large checks using `decide +kernel`.
The JSON/Python replay above is historical sanity, not a premise.

From `formalization/`, run `./replays/check-wave14-4-cold.sh`. The strict 22-module
cold replay passed with source hashes, warnings as errors, `--error=hasSorry`, and
40 axiom reports using only `propext`, `Classical.choice`, and `Quot.sound`. See
[the scope and verification record](../../../formalization/WAVE14-4-SCOPE.md).
