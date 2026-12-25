# Referee report on `research/opus-research/mazya44/PROOF.md` (Maz'ya's list, Problem 44, §5.23)

*AI-generated referee report. Not peer reviewed. The reviewed folder was not edited.*

## Verdicts

| Item | Verdict |
|---|---|
| Claim 1 (ν = 3/4, every domain in the class, n ≥ 2) | **Correct** |
| Claim 2 (every ν in (1/2,1), explicit null field on an ellipsoid) | **Correct**; the ellipsoid itself is not in the problem's class (point 3) |
| Claim 3 (every ν in (1/2,1), n ≥ 3, true conical vertex, null solution continuous on the closure for ν ≠ 3/4) | **Correct**. It is proved, not only plausible; it uses cited theorems, whose key one I checked at source |
| Problem as posed | **Answered in the negative as printed.** The printed range is very probably not the intended one, and the likely intended question (ν > 1) is **not** answered |

I found no mathematical error. The one repair I ask for is in presentation: the note should say in its header that the
disproof concerns the printed statement, and should add the paragraph on the range of ν from point 1.

## 1. The source

- **Wrong identifier in the referee brief.** arXiv:1802.04883 is an unrelated computer science paper (time-series motifs). I found no arXiv version of the
  list. I read the author's copy at Linköping, the file PROOF.md links to. PROOF.md does not use the wrong number.
- **Wording.** PROOF.md quotes §5.23 correctly: coefficient (1−2ν)^{-1}, "where ν < 1", (5.19) for ν ≤ 1/2 by [81] (n = 3) and [13] (n ≥ 3), "The proof fails for ν > 1/2",
  "Prove (5.19) under the assumption 1/2 < ν < 1". Ω has compact closure and is smooth outside one point, near which ∂Ω coincides with a cone, "not necessarily a Lipschitz
  graph". No solution class is named, and nothing is said about uniqueness or about the dependence of C.
- **What is known.** [13] is Dindoš–Maz'ya, arXiv:1007.5495, read. Theorem 4.1 there: for ν ≤ 1/2, n ≥ 3 and a domain with one conical vertex, the L^p Dirichlet problem is *uniquely
  solvable* for a range of p up to ∞, and ‖u‖_C ≤ C‖f‖_C for continuous data. It treats Lamé for ν < 1/2 and Stokes for ν = 1/2. [81] is Maz'ya–Plamenevskii; I did not obtain its text.
- **Sign.** Put α = (1−2ν)^{-1}. The symbol −(|ξ|²I + α ξ⊗ξ) is definite iff α > −1, that is iff **ν < 1/2 or ν > 1**. For 1/2 < ν < 1, α < −1: elliptic, not strongly elliptic.
  There is no other convention for ν that helps: §5.21 of the same list has α = 1/(1−2ν) > −1 with "ν is the Poisson's ratio", and (5.18) in §5.22 contains (ν−1)(2ν−1), which is negative exactly on (1/2,1).
- **Is it a misprint?** My inference, not a documented fact: yes, or a slip. The strongly elliptic values not covered by "ν ≤ 1/2" are ν > 1. Multiplying 1/(1−2ν) > −1 by 1−2ν
  without regard to its sign gives "ν < 1", which is the condition printed in §5.23. The Dirichlet problem in the printed range has null solutions for suitable domains, classical since the Cosserats (1898).
  So a request to *prove* (5.19) there cannot be what a specialist would want on reflection. I found no erratum and could not compare with the journal text.
- **Readings of (5.19).**
  - A-priori estimate for every solution continuous on the closure: refuted by Claims 1 and 3.
  - "The Dirichlet problem is solvable for each g, with the bound": also refuted for every ν. The note does not say this. For ν ≠ 3/4 let w ≠ 0 be the null solution of Claim 3. If every smooth datum G had a variational solution, then
    ∫∇G:∇w − σ^{-1}∫div G div w = 0 for all G ∈ C^∞(Ω̄); so w extended by zero would be a compactly supported distributional solution on R^n of a constant-coefficient elliptic system,
    hence analytic, hence 0. So some smooth g has no W^{1,2} solution. (A solution merely continuous on the closure was not excluded.) For ν = 3/4 and smooth domains such as the ball in n = 3, σ = 1/2 is not an eigenvalue (point 5), so Claim 1's fields are the only
    W^{1,2} solutions for their data.
  - "For each given Ω, those ν for which the Dirichlet problem is uniquely solvable": open after this note, except that ν = 3/4 always fails. The note's §5 says so in substance. For fixed Ω, uniqueness does hold for ν slightly above 1/2 (gap of
    the Cosserat spectrum at 0), so a corrected positive statement with ν < 1/2 + ε(Ω) is not contradicted. I did not try to prove it.

## 2. Claim 1

- **Identity.** For arbitrary h and coefficient c, (Δ + c∇div)(x_n∇h) = (2+c)∇∂_n h + x_n∇Δh + c∇(x_nΔh). By hand and symbolically with h unspecified. For harmonic h it vanishes iff c = −2, i.e. ν = 3/4.
- **Geometry.** The coordinates are adapted: the point is 0, the tangent plane is {x_n = 0}, and |φ| ≤ A|x'|². The pole (0,−s) is outside Ω̄ since φ(0) = 0. |x−y_s| ≥ c(|x'|+s) on the boundary: if |x'| ≤ s then |φ| ≤ As² ≤ s/2; if |x'| ≥ s it is trivial.
- **Sizes.** |∇∂_nΦ| ≤ C|·|^{-n} for all n ≥ 2, including the logarithm. Boundary: |x'|²(|x'|+s)^{-n} ≤ (|x'|+s)^{2−n}, so at most C(1+s^{2−n}). Interior at (0,s): c_n s·s^{-n}, with ∂_n²Φ ≠ 0 on the axis ((n−1)(n−2)r^{-n} for n ≥ 3, −r^{-2} for n = 2). The ratio is ≥ c/s in every n ≥ 2.
- **L¹ term.** |x_n| ≤ |x−y_s| holds on both sides of {x_n = 0}; the L¹ norm is bounded and does not rescue the estimate.
- **Numerics.** On the unit ball touching 0, s × (value at (0,s)) / (boundary maximum) tends to about 0.50, 0.885, 0.65 for n = 2, 3, 4 as s falls from 0.1 to 0.003.
- **Agreement with the literature.** Kresin–Maz'ya (arXiv:2009.01805, §4.1) give the half-space Poisson kernel with κ = (λ+μ)/(λ+3μ) = 1/(3−4ν), which is singular exactly at ν = 3/4.

Each class member has smooth boundary points away from the vertex, so Claim 1 covers every cone, Lipschitz graph or not.

## 3. Claim 2

- Δ(qe_1) = −2Σa_i^{-2}e_1 and ∇div(qe_1) = ∇∂_1q = −2a_1^{-2}e_1; and 1−2ν = −σ. So σ = 2ν−1 = a_1^{-2}/Σa_i^{-2}. With the other axes equal to 1 and a_1 = τ, σ is continuous and strictly decreasing from 1 to 0, so all of (0,1) is covered, for every n ≥ 2.
- **Class.** The text wants ∂Ω to *coincide with a cone* near the special point. An ellipsoid has no such point (not even a flat one). Read strictly, Claim 2 is outside the class; read loosely (domains smooth everywhere allowed) it is inside. The note adds Claim 3 for exactly this reason. In the strict reading only Claims 1 and 3 count.

## 4. Claim 3

**§3.1(i), uniform gaps: correct.**
- Near 0: for u ⊥ ker div, div u = div u' gives ‖∇u‖² = ⟨u,u'⟩ ≤ C‖∇u‖‖div u‖.
- Near 1: Costabel–McIntosh (arXiv:0808.2614, read). Their T_ℓ is defined on R^n from a cut-off θ supported in the ball B_0 and **does not depend on Ω**. It is pseudodifferential of order −1 (Theorem 3.2), and for each Ω star-shaped about B_0 it
  maps H^s supported in Ω̄ to H^{s+1} supported in Ω̄ (Corollary 3.4), with u = dT_1u + T_2du. So u' = T_2du is in W_0^{1,2} with du' = du. The bound is that of one fixed operator on forms supported in one fixed large ball, so it is uniform. T_n does the same for div. The citation "from memory" is accurate.

**§3.1(ii)–(iv): correct.**
- Half-space condition: the residual vanishes iff z·a = (1−2σ)|ξ'|d (by hand; symbolically for one tangential variable). The decaying space has dimension n, and the Dirichlet map is injective iff σ ≠ 1/2.
- Ball eigenvalues and completeness: L²_0 = Δ(W_0^{2,2}) ⊕ {harmonic, mean zero}, as claimed.
- Long spheroids: the Poincaré constant in x_n is uniform in τ, and both L² norms scale alike.

**§3.2: correct.** |∇(g̃−g_τ)| ≤ Cκ, since |1−g_τ| ≤ Cκ² on |x''| ≤ 2κ. One point the note passes over: norm continuity in τ at fixed κ needs the pulled-back coefficients to be L^∞-continuous although D(κ|x''|) jumps at the axis.
This holds because the jump stays at y'' = 0 for all τ and the degree-0 homogeneous field x''/|x''|, x'' = (τy_1,y_2,…), is uniformly continuous in τ.

**§3.3, constant rank: correct.**
- The order of choices is not circular: η, N_0, τ_1, I, then c and C_1, then κ.
- If σ is never in the spectrum, compactness of I gives a uniform gap at σ; the other contour point can be c/2 (or 1−c/2). The projection is norm-continuous, so its rank is constant.
- The rank inequality and its proof are right. The rank comparisons hold in both cases, σ < 1/2 (few eigenvalues on the ball, many on the long spheroid) and σ > 1/2 (none on the ball, at least one on the flat spheroid from Claim 2).
- σ is outside the essential spectrum for small κ, so it is an eigenvalue.

**§3.4, continuity: correct.**
- For smooth domains and σ ∉ {0, 1/2, 1}, L_σ : W_0^{1,q} → W^{-1,q} is Fredholm with smooth kernel. The cokernel is the same kernel by formal selfadjointness, so the index is 0. The projection onto the kernel serves as R for q = 2 and q = p.
- The perturbation is small in L^∞, hence in both operator norms. The solutions for q = p and q = 2 agree since p > 2. W_0^{1,p} ⊂ C for p > n.

**Without Claim 3** the note still refutes the printed problem: it asserts (5.19) for the range 1/2 < ν < 1, and ν = 3/4 fails for *every* domain in the class, by an elementary argument. Claim 3 is needed only for "no ν in the range can be saved".
It is existential in Ω, and its cones are close to a half-space (Lipschitz graphs). For ν ≠ 3/4 nothing is shown for the non-Lipschitz-graph cones named in the title of §5.23. The note admits this.

## 5. Classical Cosserat spectrum

- Simader–von Wahl (2006, read) restate the Cosserats' result: on a ball Δv = λ∇div v with λ_k = (n−2+2k)/k, so σ_k = k/(n+2k−2). All λ_k = 2 for n = 2; λ_k decreases to 2 for n ≥ 3. This agrees with the note. For Ω with smooth boundary the only accumulation point inside (0,1) is 1/2 (Mikhlin, Kozhevnikov).
- σ = 2ν−1 maps (1/2,1) onto (0,1), the whole range of non-trivial Cosserat eigenvalues.
- The Cosserats' 1898 note is titled "Sur la déformation infiniment petite d'un ellipsoïde élastique". So **the ellipsoid field of Claim 2 should be presumed classical**. "May be known" in the note is a little weak.
- Two-dimensional corners have essential spectrum around 1/2 that shrinks to {1/2} as the angle tends to π, consistent with the use of a small dent in Claim 3.

## 6. Own computations

`referee_check.py` (about 2 s; run with the swarm venv Python). Parts A are exact. Part B is floating point. Part C assembles −Δ and ∇div on the invariant polynomial spaces qP_k and finds eigenvalues in floating point.
- Ball, n = 3: 1/3, 2/5, 3/7, 4/9 with multiplicities 3, 5, 7, 9. Disc: only 1/2.
- Spheroids, n = 3, degree ≤ 4: σ_τ is present each time; 0.8182 is the top eigenvalue for τ² = 1/9; for τ² = 25 and 100 five eigenvalues lie below 0.2, against none on the ball. This is the mechanism of Claim 3.

The author's `check.py` was rerun: all zeros.

## 7. Literature

No earlier answer to Problem 44 found. Searched on 25 December 2026:
- OpenAlex, all citing works returned for the list (about 60): several 2026 items settle neighbouring problems (43 on L^p-dissipativity of the Lamé operator, 32–35, 54, 56). None, by title, concerns §5.23.
- arXiv API, zbMATH Open, one Crossref query, Zenodo, general web, and a web search restricted to hexagonmath.org.

The nearest classical facts are the Cosserat null fields and the ν = 3/4 singularity of the half-space kernel. The ingredients are therefore known; what may be new is the observation about this problem.

**Not reached:** the journal version of the list and any erratum in it; Maz'ya–Plamenevskii [81]; Kozlov–Maz'ya–Rossmann, Chapter 3 (a sentence there on ν > 1/2 would matter for point 1); preprints.org pages (bot-block, not pursued); Costabel's lecture slides (certificate error); one Crossref query and two OpenAlex title/abstract queries that failed.

## 8. Requested changes to the note

1. Header: "the statement *as printed* is false". Add that (1/2,1) is exactly the range without strong ellipticity, that a slip is likely, and that the remaining strongly elliptic range ν > 1 is untouched.
2. Say that Claim 2's ellipsoids are not literally in the class, and call the field classical in spirit (Cosserat 1898).
3. Optional: the two small additions above (L^∞-continuity in τ, §3.2; T_ℓ independent of Ω, §3.1(i)) and the non-existence remark of point 1.

## 9. Not checked

- Standard theorems used as quoted: L^p theory of elliptic boundary problems on smooth domains, Bogovskiĭ, Weyl.
- No numerical eigenvalue computation on a domain with a conical dent.
- Whether (5.19) holds for ν > 1, or for given Ω and ν slightly above 1/2.
