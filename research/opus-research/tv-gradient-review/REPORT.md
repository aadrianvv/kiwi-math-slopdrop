# Referee report on `tv-gradient-bv/PROOF.md`

AI-generated referee report; it has not been peer reviewed. The reviewed folder was not changed.

## Verdict

**Main theorem (2 ≤ N ≤ 7): correct, as far as I can determine.** I looked for an error in every step and found none that affects
the result. I also found a second, shorter derivation of Sections 4–5 (below, "Independent proof"), which gives the same conclusion by the
implicit function theorem and avoids several of the steps most open to doubt. The repairs listed are small and all written out here.

| Item | Verdict |
|---|---|
| (F1) u Lipschitz | correct; quoted correctly. Not needed as an input: proved below (R1) |
| (F2) level sets minimise F_t for all t | correct |
| (F3) regularity up to ∂Ω | correct; reference and two details to be repaired (R2, R3) |
| (F4) Harnack with conormal boundary | correct |
| (F5) Schauder | correct as a standard statement; Lieberman's paper not opened |
| Lemma 1 | correct |
| Lemma 2 | correct |
| Lemma 3 | correct, with detail R3 at ∂M |
| Lemma 4 | correct |
| Lemma 5, gaps, positivity (4.4) | correct |
| Section 5 (formula (5.1), SBV, trace) | correct, with detail R4 |
| Section 6 (globalisation) | correct |
| Section 7 (N ≥ 8) | the local statement near regular components is plausible by the same proof; the Simons-cone rate is only a heuristic and was not checked |

**Scope.** Open Problem 8.1 is posed for all N ≥ 2. The theorem answers it for 2 ≤ N ≤ 7 only, so it is a partial answer. The text says so.

## The problem as printed (point 4)

I read both sources.
* Brezis 2023, §8: Ω smooth bounded domain in ℝ^N, N ≥ 2, f smooth on Ω̄, Φ(u) = ∫|∇u| + ½∫|u−f|² on BV ∩ L², no boundary term. Theorem 8.1
  there: ∇U ∈ L^∞, in general not continuous. "Open Problem 8.1 ([20, Open Problem 1]). Does ∇U belong to BV(Ω)?" N = 1 is known.
* Brezis 2019: Open Problem 1 is **for N ≥ 2** (∇U ∈ BV? at least, is ΔU a measure?). Open Problem 2 is also **for N ≥ 2** (is ∂U/∂n = 0 on ∂Ω
  "at least in some weak sense (to be determined)"?). The assignment describes these as problems on the one-dimensional case; they are not. The paper
  *solves* N = 1 and poses N ≥ 2.

The theorem answers exactly these questions for 2 ≤ N ≤ 7. The sense of the boundary condition was left open by Brezis, and the BV trace is a
natural choice; the proof even gives |∇U·n|(x) → 0 (a.e. representative) as x → ∂Ω.

## Independent proof of Sections 4–5

Notation of PROOF.md: M a component through a non-facet point x₀, coordinates (s,y), I_T = 𝓙 − T V, 𝒳 = C^{1,α}(M̄), B₀ = D²I_t(0) ≥ 0, K₀ as in Lemma 4.
I take Lemmas 1–4 as given (checked below).

1. **One smooth curve of candidates.** The map (ψ,T,σ) ↦ (I_T'(ψ), V(ψ) − σ) ∈ 𝒴×ℝ is C^∞ near (0,t,0), and its derivative in (ψ,T) is K₀, an isomorphism.
   By the implicit function theorem there are ε₁, κ₁ > 0 such that all solutions with ‖ψ‖_𝒳, |T−t| < ε₁, |σ| < κ₁ are (ψ*_σ, T*(σ)), with σ ↦ ψ*_σ ∈ 𝒳 and T* of class C^∞.
   By Lemma 3, *every* leaf passing close to M is one of these.
2. **They foliate, from stability alone.** η₀ = ∂_σψ*|₀ satisfies B₀η₀ = G₀V₀', V₀'η₀ = 1, so G₀ = B₀(η₀,η₀) ≥ 0. If B₀ has a kernel, it is spanned by some φ₁ > 0;
   testing with φ₁ gives G₀ = 0, so η₀ is a positive multiple of φ₁. If B₀ is positive definite, testing with η₀⁻ gives −B₀(η₀⁻,η₀⁻) = G₀V₀'η₀⁻ ≥ 0, so η₀ ≥ 0, and (F4)
   gives η₀ > 0 on M̄. So ∂_σψ*_σ ≥ c₀ > 0 for small σ, and x ↦ w(x) := the label σ of the graph through x is a well-defined C^{1,1} function near M in Ω̄ with ∇w ≠ 0
   (ψ*_σ is bounded in C²(M̄)).
3. **u is a function of w.** Work in {|w| < κ'} with κ' small. Let S be the set of labels whose graph is a leaf, together with limits. On these graphs u = T*(σ). If σ lies in a gap (a,b) of S,
   all points with w ∈ (a,b) are facet points; that region is connected (M is), so u is constant there and T*(a) = T*(b). Hence u = φ(w), φ continuous, φ = T* on S,
   constant on gaps, φ' = T*'·1_S a.e.
4. **Rolle.** T*(a) = T*(b) gives a zero of T*' in (a,b), so |T*'(a)|, |T*'(b)| ≤ (b−a) sup|T*''|. Gap widths sum to at most 2κ'. (A gap reaching the end of the interval
   gives one bounded jump.) So φ' ∈ SBV with bounded density, and ∇u = φ'(w)∇w ∈ SBV near M, with ∇w Lipschitz and ∇w ≠ 0. ∎

So near each non-facet point U = φ(w), with w of class C^{1,1} and without critical points. T* is the derivative of the isoperimetric-type profile
j(σ) = min{𝓙(ψ): V(ψ) = σ, ψ near 0}, and φ is what the convex envelope of j selects. This is the N = 1 picture (u = f or constant), with j' in place of f.

## The numbered points

**1. Lemmas 1–3.** Rederived.
* *Lemma 1*: the only delicate case is u > T a.e. near x with u(x) = T. The density bound for {u < T'}, uniform as T' ↓ T, excludes it. The second case follows by u → −u, since
  {−u > −T} is the complement of {u ≥ T}.
* *Lemma 2*: nested sets with smooth boundary have equal (half-)tangent planes at a common point; on ∂Ω this uses orthogonality of both. The same T occurs in both equations, so
  the difference solves a homogeneous linear equation, and (F4) applies.
* *Lemma 3*: a monotone subsequence t_i → t gives E_i → {u>t} or {u≥t}. The limit boundary contains x ∈ M, so by Lemma 2 it contains all of M and nothing else in the tube.
  Hausdorff convergence and ε-regularity then give one graph over all of M. Compactness of M and multiplicity one (limits of *sets*, not of varifolds) are what make this global.
  The claim covers both types of set. I found no gap.

**2. Lemmas 4–5.** Correct. Index 0: B₀+λ is an isomorphism 𝒳 → 𝒴, λ is compact, the border has finite rank. Injectivity: B₀η = τV₀', V₀'η = 0 ⇒ B₀(η,η) = 0 ⇒ (B₀ ≥ 0) B₀η = 0 ⇒ τ = 0;
a non-zero kernel element has one sign, so V₀'η ≠ 0. Uniformity near the single leaf M is a perturbation argument. Uniformity over Ω̄ is by a finite cover.
The signs in B̄v − τV'(ψ₂) = 0 and V̄'v = h are right, and (4.1)–(4.3) follow.

**3. Boundary regularity.** I read the relevant statements of De Philippis–Maggi: Lemma 2.8, Theorem 2.9 and Theorem 3.1 are quoted correctly, and cover the anisotropic x-dependent integrand produced by
flattening ∂Ω. Their Corollary 1.4 is *not* enough (for general contact angle it gives an empty boundary singular set only for N = 3), and PROOF.md rightly uses only a step of its proof. The complete result for
zero contact energy is Grüter, Manuscripta Math. 58 (1987) 295–344: by its zbMATH review (Zbl document 3985732) n-dimensional area minimisers in ℝ^{n+1} with free boundary have singular set of dimension at most n−7,
hence none when N = n+1 ≤ 7. I did not open the paper itself. The reflection argument is correct; see R2.

**5. Structure facts.** Used: (F1)–(F3), as listed. All hold up to the boundary for smooth Ω. Tangential contact of a level set with ∂Ω from inside is excluded by the density estimates and the blow-up. Porretta's Theorem 1.2 is quoted
correctly (every smooth Ω, every N, f ∈ W^{1,∞}).

**6. Volume constraint and degenerate leaves.** No volume constraint exists in the problem. The volume is only a parameter for the leaves, chosen because it stays regular where t does not. B₀ (which contains the term in f and the Robin term from ∂Ω through the
coordinates) is only non-negative. When it has a positive kernel function, dψ/dt is infinite, but dT/dσ = 0 and dψ/dσ is finite. The bordered operator is invertible exactly in this case too, because volume detects the positive kernel.
Stability is used only at M. Inside a flat band there are no leaves and none are needed: the subtraction uses the two edge leaves, both critical for the *same* I_T, and in the proof above the smooth curve (ψ*,T*) continues through the band although its
members there are not level sets and may be unstable.

**7. Critical levels.** This is where I expected a gap; there is none.
* No level boundary S({u>T}) or S({u≥T}) is ever singular when N ≤ 7. So two components cannot merge at a point: merging takes place across a facet with non-empty interior. Isolated extrema and saddles do not exist (Lemma 1).
* The argument never needs a global foliation. Each of the components meeting such a facet has its own one-sided or two-sided neighbourhood W, and interior points of the facet are facet points, where ∇u = 0.
* Ω̄ is compact and every point is a facet point or lies in some W (Section 6). So only finitely many neighbourhoods occur, and accumulation of infinitely many topology changes is excluded automatically.

**8. Uniform constant.** In one W the constant is a bound for |T*''|, common to all its bands. There are finitely many W. The sum of |G_a|+|G_b| is at most C Σ(b−a) < ∞. In each W the bands are disjoint label intervals. Correct.
The constant depends on U through the compactness argument, so there is no explicit bound; the text says this.

**9. Test cases.**
* N = 1: the method reduces to u = f or constant, with f(a) = f(b) on a thin band, hence |f'(a)| ≤ (b−a) sup|f''|, consistent with Brezis's Theorem 1.
* Radial: `check_radial.py` runs and gives bands 4, 7, 9, 5, 0 and largest ratio about 1450, as stated. Near the centre of a ball the density bound forces a facet, so 1/r does no harm.
* Planar, non-radial (`check_planar.py`, floating point): in a strip with data non-monotone in x and dependent on y, the bordered Newton system traces the whole curve (ψ*,T*), through curves that are unstable (lowest Jacobi eigenvalue −7.5).
  On the stable leaves the lowest eigenvalue is 11.6 and η ≥ 0.85. The predicted band (1.252, 1.748) has T* = 18.00 at both ends and T*'/width = 23.9 there. The prediction agrees with a direct ROF solution to 0.094–0.114 (maximum) and 0.004–0.007 (mean), over a range of 23.
* Double peak in an elongated rectangle: the computed |∇u| is 0 to four decimals near the merging point, while |∇f| reaches 13.3 there. Merging happens through a facet.

## Repairs and details to add

**R1. (F1) can be dropped.** Suppose x ∈ Ω̄ has essential lower limit of u smaller than its upper limit, and take t < t' strictly between. Then x ∈ S({u>t}) ∩ S({u>t'}). Near x both are graphs ψ ≤ ψ' touching at x,
and v = ψ'−ψ ≥ 0 satisfies B̄v = (t'−t)V'(ψ') ≥ 0 locally, including the conormal condition. By (F4) v ≡ 0 near x, so (t'−t)V'(ψ') = 0, a contradiction. So u is continuous on Ω̄. The rest of the proof uses only continuity and then
gives the Lipschitz bound itself, since u = φ(w).

**R2. No monotonicity formula at the boundary is needed.** By Theorem 2.9 a blow-up at a boundary point is a minimiser K in H, free on ∂H, non-trivial by density. Its mirror double K' minimises perimeter in ℝ^N: for a competitor G,
G∩H and the mirror image of G∖H both compete with K, so P(K') = 2P(K;H) ≤ P(G). For N ≤ 7 an entire perimeter minimiser is a half-space, so K' is a half-space; being mirror symmetric and non-trivial in H, its boundary is orthogonal to ∂H. Then the excess tends to 0
by (2.58), and Theorem 3.1 applies. Cite Grüter 1987 for the complete statement.

**R3. ε-regularity at ∂M in Lemma 3.** Theorem 3.1 is centred at points of cl(H∩∂E_i) on ∂H, so one must know that S(E_i) reaches ∂Ω near each point of ∂M. This follows from the L¹ convergence of traces (2.59): the trace of E_∞ on ∂Ω has both values near
the point, hence so does that of E_i for large i.

**R4.** The C^{1,1}(M̄) bound for Ψ_σ outside the hull needs η_{σ±} ∈ C^{1,1}(M̄). It holds: ψ_{σ±} ∈ C^{2,α}, so the linear equation for η has C^{1,α} coefficients.

## Literature

No earlier answer to Problem 8.1 was found.
* OpenAlex: about 47 works citing Brezis 2023 (many from 2025–2026, on Problems 2.2, 2.4, 2.5, 3.1, 5.2 and others; by title none concerns §8), and the works citing Porretta's paper. Nearest by title: "H¹ regularity of the minimizers for the inviscid total variation and Bingham fluid problems for H¹ data" (Nonlinear Anal. 2025) and "Lipschitz regularity for manifold-constrained ROF elliptic systems" (arXiv:2411.19166); both titles concern first-order regularity. I judged these works by title only.
* arXiv (abstract queries), zbMATH Open (reached, 10 hits on TV minimisers and regularity, none second order), Crossref since mid-2024, general web, and one web search aimed at Zenodo and hexagonmath.org and one at Zenodo.
* Known related work: Caselles–Chambolle–Novaga 2011, Mercier, Porretta 2021 (moduli of continuity, Lipschitz, W^{1,p}); Chambolle–Łasica (jump inclusion); Rybka and co-authors (N = 1, Dirichlet).
* Not reached: OpenAlex free-text search and the list of works citing Brezis 2019 (rate limit), MathSciNet, Google Scholar. No separate search was made for Bonforte–Figalli, Valkonen, Jalalzai or Kirisits–Scherzer–Setterqvist.

Given how many problems of this list were settled recently, the novelty statement should remain "none found".

## Not checked

* Full texts of Grüter 1987, Lieberman 1988, Caselles–Chambolle–Novaga 2011 and Mercier.
* The proofs inside De Philippis–Maggi and Porretta (statements only).
* Schauder theory up to ∂M was used as standard and not rederived.
* The remarks for N ≥ 8 in Section 7 and consistency check (iii) of PROOF.md, both labelled heuristic there. No computation here is rigorous.

## Script

`python check_planar.py` (numpy; about 20 seconds; one thread, floating point, illustration only).
