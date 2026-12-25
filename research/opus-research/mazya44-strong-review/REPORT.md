# Referee report on `research/opus-research/mazya44-strong/PROOF.md` (Maz'ya's list, Problem 44, §5.23, range ν > 1)

*AI-generated referee report. Not peer reviewed. The reviewed folders were not edited.*

## Verdicts

| Claim | Verdict |
|---|---|
| n = 3: (5.19) for every ν > 1 and every cone with smooth cross-section (Theorems 1 and A) | **Correct.** Every step rederived. No repair needed; one optional sentence on uniqueness (point 3) |
| n ≥ 4: (5.19) fails for 1 < ν < (n+1)/4 (Theorem B) | **Correct with a stated repair.** The eigenvalue formula, its sign and the threshold are right, and the failure for finite-energy solutions with smooth data is proved. The sentence "So (5.19) fails" must name the solution class: for solutions already known to be continuous on the closure, the inequality is *not* refuted by these domains; it holds there (point 4) |
| Problem 44 as printed (1/2 < ν < 1) | Not addressed by this text, as it says itself |

**Novelty risk: moderate for n = 3, high for the mechanism of Theorem B.** The 1983 paper the author cites already contains the n = 3 positive result for thin conical notches, for all strongly elliptic systems, hence for ν > 1 (point 6). The text does not say so and should.

## 1. The problem and the reading adopted

I extracted §5.23 from the author's copy of the list. The quotation in PROOF.md is accurate: "where ν < 1", (5.19) "holds provided ν ≤ 1/2" by [81] for n = 3 and [13] for n ≥ 3, "The proof fails for ν > 1/2", "Prove (5.19) under the assumption 1/2 < ν < 1".

- The list says nothing about ν > 1. So Theorem A for ν > 1 is **not** the background result quoted in the list. That background is ν ≤ 1/2; the text says that its own proof also covers ν < 1/2 and that this was known.
- The reading "ν > 1 was meant" is a guess, and the text labels it so. Some support: the 1983 paper by Maz'ya, Nazarov and Plamenevskii (§4, 2°) treats the three-dimensional Lamé operator for "σ ∉ [1/2, 1]", which is exactly ν < 1/2 or ν > 1. So one author of the list had this range in print.
- "Smooth cross-section" and "smooth outside one point" match the list. ω̄ ≠ S² is automatic for a smooth cone.

## 2. Equations and (E1), (E2)

Rederived by hand from Lu = −curl curl u + k∇div u.
- curl(r^λ(a e_r+v)) = r^{λ−1}[c e_r + e_r×w] with w = (λ+1)v − ∇a. Then curl curl u = r^{λ−2}[(div w)e_r + rot c − λw]. This gives (R) and (T) exactly.
- Testing (T) with v̄ uses ∫∇a·v̄ = −∫a(D̄ − (λ̄+2)ā) = −X̄ + (λ̄+2)A and ∫∇D·v̄ = −∫|D|² + (λ̄+2)X. The result is (E1), all signs correct. (E2) and (C) are immediate. **(E1) and (E2) are correct.**
- With E1 and E2 entered independently in `referee_check.py`, sympy confirms y, V, G in (4.1), Re(E1), (4.2), Q(x₀), Q(2) and both factors at x₀.

**§3 (λ = 0): correct.** (3.1) holds, X is real, the constants 4 − 4/(k+1) = 4k/(k+1) are right. ω need not be connected.

**§4 (λ = iτ): correct.** For 0 < s < 1: V ≥ 0 gives x ≤ x₀ < 2, both factors decrease in x, and the convexity argument for Q is valid since Q(2) < 0 < Q(x₀). For s < 0 the inequality (x²−2x) + τ²w(w−2) ≤ 0 has two positive terms on the left. ν > 1 corresponds to s = 1/(2ν−1), which covers all of (0,1).

**§5: correct.** The adjoint symmetry λ → −1−λ̄, the cancellation of the τ-linear cross terms, the bound on Im λ uniform for k in compact sets, the homotopy to k = 1 and the count there all hold. The homotopy needs no eigenvalue on the boundary of the rectangle only, and that is what §§3–4 give.

## 3. §6 and the exponents

No published Green-matrix estimate is quoted; the text derives what it needs from energy, Sobolev, local estimates and Kondrat'ev's theorem. I checked each item.
- (i) |w(x)| ≤ C s^{−3/2}‖w‖_{L²(B)} ≤ C s^{−1/2}‖∇w‖ by Hölder and Sobolev, with the extra factor d/s from the boundary gradient estimate. The duality step is right.
- (ii) |x|^{−1/2}·|x|^{−1/2}(|y|/|x|)^δ, and one factor |y|^{−1} for the gradient. (iii) by symmetry. (iv) s^{−3/2}·s^{−1/2}·min(1,d/s).
- Shell sums: (R/|x|)^{1+δ} for R ≤ |x|/2 and (|x|/R)^δ for R ≥ 2|x|. Both converge for every δ > 0, however small.
- So the only input about the cone is δ > 0. The critical exponent moves with the cone and with ν but never reaches 0, so **every ν > 1 and every smooth cross-section are covered**. The constant blows up when the exponent tends to 0; the text claims no uniformity.

**Extremes** (exact solutions through Legendre functions, floating-point roots, azimuthal numbers 0, 1, 2). First exponent > 0:

| removed half-angle | ν = 1.001 | ν = 1.05 | ν = 2 | ν = 50 |
|---|---|---|---|---|
| 0.1, m=0 / m=1 | 0.0045 / 0.197 | 0.064 / 0.191 | 0.153 / 0.171 | 0.165 / 0.165 |
| 0.01 | 0.0020 / 0.104 | 0.049 / 0.102 | 0.090 / 0.096 | 0.094 / 0.094 |
| 10⁻⁸ | 0.0019 / 0.0269 | 0.021 / 0.0267 | 0.0258 / 0.0263 | 0.0262 / 0.0262 |

They are small but positive, and at 10⁻⁸ close to the published asymptotics 1/(2|log ε|) = 0.0271 when ν is not near 1. For the half-space the exponent is 1. Winding-number counts over −0.52 ≤ Re λ ≤ 0.0015, |Im λ| ≤ 6, for ω of half-angle 0.05 up to π−0.002, ν ∈ {1.001, 1.05, 2, 20, 0.3} and m = 0, 1, 2 show no eigenvalue.
(For m = 0 the determinant has one zero, at λ = 0, for every k; there the two solution families coincide, and §3 excludes a true eigenvalue.) The author tested m = 0 only. Non-circular cross-sections are covered by the proof alone.

**Optional sentence.** Theorem A speaks of "a solution". It is the only one in C(Ω̄): the difference of two is bounded with zero data; since −1 ≤ Re λ ≤ δ contains no eigenvalue it is O(r^δ) near O, so it has finite energy and vanishes. Thus (5.19) holds for every solution in C(Ω̄).

## 4. §7 and Theorem B

**What the 1983 paper says** (I read the Russian text layer of the copy in the author's scratch folder; formulas are partly garbled by OCR).
- Theorem 3.1: the asymptotics when the matrix has simple eigenvalues. Theorem 3.2: without simplicity, "without proof".
- Theorem 4.1, for 2m < n and data in C(∂G)∩W^{2m−1/2}: (a) if 2m = n−1, the maximum modulus estimate (4.8) holds; (b) if 2m < n−1 and all Re μ_τ > 0 it holds, and if some eigenvalue has negative real part it "is evidently violated".
PROOF.md reports (b) correctly and omits (a).

**Sign and threshold.** Recomputed: Γ_nn(e_n) = c_n[1 − (n−3)/(4(ν−1))], negative iff ν < (n+1)/4. For n = 3 the bracket is 1, so there is no failure range, which agrees with Theorem A. There is no overlap with the refereed failure on (1/2,1), where strong ellipticity is lost; the two mechanisms are unrelated.

**Multiplicity: the reduction is valid, and can be bypassed.** In the O(n−1)-invariant class two explicit families span the solutions regular off the removed axis: U₁ = αz∇h_λ − (α+2)h_λe_z and U₂ = ∇h_{λ+1}, h_l the zonal solid harmonic of degree l.
For small λ, normalised, h_λ ≈ 1 + p|x′|^{3−n}z^{n−3} and h_{λ+1} ≈ z + q|x′|^{3−n}z^{n−2} near the axis. Here p = λp₀, q = λq₀, p₀ < 0, and q₀ = p₀/(n−2) (from the expansion of the potential of a line charge). The 2×2 boundary determinant at angle ε vanishes, to leading order, iff

−(α+2)q − αp = 2(1+α)pq ε^{3−n}, that is λ = −(ε^{n−3}/p₀)[1 + (α/(1+α))(n−3)/2],

which is the author's formula, with −1/p₀ = cap(σ)c_n. The root is a simple sign change of a real function, so it persists for small ε. I wrote only the leading order; with remainder bounds this would replace the citation and settle the author's worry about multiplicity.

**Numerical check of the key exponent.** Roots of the exact determinant (hypergeometric functions, 30 digits), λ/ε^{n−3} at ε = 0.001 against the formula:

| n, ν | formula | computed |
|---|---|---|
| 4, 1.05 / 1.2 / 1.25 / 1.3 / 2 | −1.27324 / −0.07958 / 0 / 0.05305 / 0.23873 | −1.2716 / −0.07957 / 6·10⁻⁷ / 0.05305 / 0.23879 |
| 5, 1.2 / 1.45 / 1.55 / 3 | −0.75 / −0.05556 / 0.04545 / 0.375 | −0.75000 / −0.05555 / 0.04546 / 0.37500 |
| 6, 1.3 / 1.7 / 1.8 | −0.95493 / −0.04547 / 0.03979 | −0.95493 / −0.04547 / 0.03979 |

**The unbounded solution: correct.** λ₀ > 1−n/2 gives finite energy; f = [L,χ]u₀ is smooth up to ∂Ω and vanishes near O; −z is smooth data. The exterior of the thin cone is a Lipschitz graph.

**Required repair: name the solution class.** Theorem B shows: for some smooth g the unique finite-energy solution is unbounded. This refutes "(5.19) for the solution of the Dirichlet problem", the sense of the 1983 theorem and the natural one. It does not refute the a-priori reading "every u ∈ C(Ω̄) solving the system satisfies (5.19)". For small ε that reading is *true* in the same Ω. Sketch:
- λ₀ is the only exponent in [1−n/2, 0]: the other small ones, belonging to vectors orthogonal to e_n, have μ > 0 since Γ_tt(e_n) = c_n[1+1/(4(ν−1))] > 0; as ε → 0 the rest tend to integers outside this interval.
- Boundedness of u is one linear condition c(g) = 0, where c(g) = ∫g·∂ζ dS and |∂ζ| ~ |y|^{1−n−λ₀}. The integral converges absolutely because λ₀ < 0, so c is continuous on C(∂Ω).
- When c(g) = 0, subtract |x|^{λ₀}ψ⊗∂ζ(y) from the Poisson kernel. The corrected kernel is uniformly integrable in y: for |y| > 2|x| by the next, positive exponent; for |y| < |x|/2 because λ₀ < 0 for the subtracted part and λ₀ > 2−n for the kernel.

So Theorem B should read "(5.19) fails for the energy solution with smooth data; the Dirichlet problem is not solvable in C(Ω̄) for all smooth g". Theorem A holds in both readings.

## 5. Author's scripts

`check.py` was rerun (about 4 min): it finished and no printed cone eigenvalue lies in the strip. `cone_fem.py` was read, not rerun; the determinant check above replaces it with better accuracy.

My script: `referee_check.py` (about 1 min, swarm venv Python). Part A is exact; B and C are floating point. The first-exponent table of point 3 came from a separate scratch scan using the same functions.

## 6. Literature and novelty

- **Maz'ya–Nazarov–Plamenevskii 1983, Theorem 4.1(a)**: for n = 3, m = 1, the maximum modulus estimate holds outside every sufficiently thin cone, for every operator satisfying Gårding's inequality. This includes Lamé with ν > 1, which the paper covers explicitly (formula (4.4)). So Theorem A is **not new for thin notches**, the most conspicuous non-graph cones. This must be credited.
- **Kozlov–Maz'ya–Roßmann, "Spectral problems…"**: only the table of contents was reached. Relevant: Ch. 3 (Lamé; 3.6 "Estimates for the width of the energy strip"), 11.1, 11.3 "Second order systems", 11.5 "Exterior of a thin cone", 11.9 "The Dirichlet problem in domains with conic vertices". Sections 11.3, 11.5 and 11.9 could contain Theorem 1 or B, or strong parts of them. From memory, unverified, 11.1 gives the eigenvalue-free strip for all Lipschitz-graph cones, as PROOF.md also recalls.
- **Maz'ya–Roßmann 1992**: text and abstract not reached. A survey (arXiv:1508.04993) says that they prove failure outside a thin cone in R^n, n ≥ 4, for scalar operators of order 2m ≥ 4. That is the same type of result as Theorem B, not the same statement.
- **[81], Maz'ya–Plamenevskii**: not reached. zbMATH (Zbl 0561.73020; translation Zbl 0597.73027, AMS Transl. (2) 123, 109–123) describes Lamé and Stokes in cones, with no range of ν.
- The Rostock 1997 abstract takes γ = 1−2ν positive; Dindoš–Maz'ya takes ν ≤ 1/2. Neither covers ν > 1.
- Searches on 25 Dec 2026 (OpenAlex, Crossref, zbMATH Open, arXiv API, Zenodo, general web) found no paper proving Theorem A for all cones with ν > 1. A 2026 Zenodo item on cones and Lamé (23512620) is about crack tips and defects, judging by its description.

What seems new: the absence of eigenvalues for ν > 1 and *arbitrary* smooth non-graph cones in R³, and the explicit threshold (n+1)/4. "Seems", because the book was not read.

## 7. Requested changes

1. Theorem B and the verdict: name the solution class, as in point 4.
2. Credit Theorem 4.1(a) and formula (4.4) of the 1983 paper for n = 3, ν > 1, thin notches; mention its range σ ∉ [1/2,1] as (weak) evidence for the reading ν > 1.
3. State in §9 that KMR sections 11.3, 11.5 and 11.9 are the first places to check for priority.
4. Optional: the uniqueness sentence (point 3); the determinant derivation in place of the multiplicity remark.

## 8. Not checked

- The proofs in the 1983 paper; Kondrat'ev's theorem, Gohberg–Sigal and local elliptic estimates (used as quoted).
- Remainder bounds in my determinant derivation, and full details of the a-priori sketch in point 4.
- Numerics for non-circular cross-sections; n ≥ 4 with ν ≥ (n+1)/4.
- The texts of KMR, [81] and Maz'ya–Roßmann 1992; hexagonmath.org was not searched separately.
