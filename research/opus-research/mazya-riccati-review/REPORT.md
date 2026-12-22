# Referee report on `mazya-riccati/PROOF.md` (Maz'ya 2018, §6.8, Riccati equation with one boundary singularity)

AI-generated referee report. Not peer reviewed. The referee did not write the proof and did not edit its folder.

## Verdict

| Part | Verdict |
|---|---|
| (i) positivity; a solution bounded near O is 0 (§1.1) | **correct** |
| (ii) non-tangential expansion, (1+κλ₁)(1+κλ₂)=4 (§§2–7) | **correct** |
| (iii) existence of u_C for every real C (§§8.3–8.5) | **correct** |
| (iv) uniqueness, strict order, bounds of statement 3, homeomorphism (§§8.1, 8.2, 8.5) | **correct** |
| (v) variable coefficients and a positive-definite matrix A | **correct** |

No gap was found. Every displayed computation and every maximum-principle comparison was redone by hand, starting from the assumption that
one was wrong. The remarks at the end concern wording, not substance. This is one referee's reading of a long proof; it is not a formal verification.

## 1. The statement

- The page image of p. 28 (rendered from the author PDF) prints "smooth positive functions given on Ω̄" **with the overline**; text extraction
  drops it. So α, β are bounded below up to O, and the hypotheses of PROOF.md are the printed ones.
- The theorem answers the printed question. "u = 0 on ∂Ω" is read as "u has no singularity at O", which then forces u ≡ 0.
- The solution class C²(Ω)∩C(Ω̄∖{O}) is an interpretation (none is printed), and a natural one. No sign or growth is assumed.
- Zeraoulia (Zenodo 20724555 = preprints.org 202606.1958): there α=β=((1−γ)/γ)V^{−γ} → 0 along the normal at O, with no limit at O. So α, β are not positive and
  continuous on Ω̄, and the example lies outside the hypotheses. Its abstract says it does not settle the nondegenerate problem. No conflict.

## 2. Exactly solvable case α=β=c

e^{cu} is positive harmonic with boundary value 1 off O, so it is 1+aP with a ≥ 0 (a<0 would make it tend to −∞ non-tangentially). Then κ=1/c, φ=c⁻¹log sin θ, C=c⁻¹log a+const.
This satisfies the ODE and κ formula, and statement 3 holds with equality. The family was tested against 3.3, 3.4, Lemma 4(B), Lemma 5B, (6.1), 6.6, (7.1): all are consistent, including the
boundary layer, whose width is θ ~ e^{−s}. "Non-tangentially" is essential, since u=0 on the edge while φ→−∞.

## 3. Step-by-step check

- **§1.2.** Under a conformal map Δ and A∇u·∇u scale by the same |F'|², and A becomes RᵀAR with R a rotation. That is why the general matrix A is needed even for diag(α,β),
  and why κ depends only on the eigenvalues. Only |Q−Q₀| ≤ Ce^{−s} and a Lipschitz bound on Q are used, so A Lipschitz up to O would do.
- **Lemma 2.** ψ'=1+MF₀(ψ) and ∫dω/(1+MF₀)=2π/√((1+Mλ₁)(1+Mλ₂)) rederived; uniqueness of M ≥ 0 and of φ up to a constant is right. For α≠β no exponential substitution
  linearises the equation, so the frozen classification really is needed.
- **§3.** (3.1), the log-sum rule, the Bernstein bound (2|D²u|² ≥ (Δu)² ≥ μ²|∇u|⁴ in the plane) and the Carleson bound are right. The Carleson step needs only q small in the Fefferman–Stein inequality.
- **Lemma 4.** Lower bound: V₋ is −∞ on Y=h and on W=0, and V is finite there. Upper bound: at the corner points (±1,0) one has S ≥ m' and limsup V ≤ m', and
  on X=±1 U_± = κ_Q log(1/Y) ≥ 0. So the comparison closes. This device is what gives the exact rate 1/b.
- **Lemma 5A (critical drift 2/Y).** L₀Y^{−1/2}=−¼Y^{−5/2}, and L₀Y^{−1}=0: the edge is an entrance boundary, so no edge datum is needed and the oscillation decays by a fixed factor.
  Both halves of the claim are right. The contraction depends only on the total oscillation C₀, so applying it to osc over ℍ gives 0 at once.
- **Lemma 5B.** The two-sided bound on a_R and the sliding argument are right; w→0 both as Y→0 and as Y→∞, so the supremum is attained after translation in X.
- **Prop. 6.5.** θ^{−1/2} is a supersolution because θb_θ→2 > 3/2 uniformly over 𝒦 (6.3). So V_s has its extrema over the middle angles, where compactness and translation invariance give attainment. The
  "regular" solution ℓ(Y) (V_s=−1/b) is excluded by monotonicity of max_θV, which comes from u being unbounded; Lemma 2 then leaves only κ, for the supremum and the infimum. No growth
  hypothesis is smuggled in: the anisotropic Liouville theorem is proved only for blow-up limits, and only that is needed.
- **Lemma 6.6.** The three cases λ_n→∞, λ∈(0,∞), 0 are exhaustive. In the third, u_n/λ_n→Y needs the boundary bound u_n ≤ CλₙY, which does follow by the argument of 3.4, and
  u_θ→∞ follows from the harmonic-measure bound u ≥ N_sθ. δ and S are uniform because the proof is by contradiction along arbitrary sequences.
- **Lemma 7.** The drift field satisfies b_θ ≥ (μ/2)X_θ and |b_s| ≤ 2ΛX_θ; f₁, f₂, f₃ satisfy |f'|,|f''| ≤ f. The order of choices (δ from 6.6, then η, S, s*, and ε→0) is consistent.
  This lemma answers "why does equality of the non-tangential constants force equality": near the edges the drift points away from the edge, so the middle angles control the thin wedges.
- **§7.1–7.2.** Both residual computations are right. The exclusions of a(s)→+∞ and a(s)→−∞ use only the allowed cases of (3.1); the second needs only that Z₊⁰ is a supersolution.
- **§8.** Order, the bounds of statement 3, the Leray–Schauder bounds (uniform in σ), the choice of M by continuity, passage to the limit, and the homeomorphism are right. Ω need not be simply connected.

## 4. Numerics (floating point, exploratory; not part of any proof)

`numerics.py` in this folder (run with the swarm venv's python; about 45 s) is independent of `check.py`. It solves the equation in the half-disc in the variable e^{b(u−κs)} with a perturbed matrix and three unrelated far-end data sets
for diag(1,4), [[2,.7],[.7,1]] and diag(3,3).
- κ by shooting agrees with the formula to 8 decimals: 0.44300047, 0.73102206, 0.33333333.
- u_s at mid-angle tends to κ; for diag(1,4) and profile data it is 0.4429 at s=7. g−κs settles to a data-dependent constant. The distance to φ over the middle angles decreases with s until far-end effects appear.
- Convergence is slower for [[2,.7],[.7,1]]: with sin³ data the profile error is still 0.15 at s=7. This is a truncation effect of the experiment and does not contradict the theorem.
- The bounds of statement 3 held in all six pairs tested (at s=1, mid-angle; the mid-angle gap at s=4 stands in for C₂−C₁, and μ, Λ are the true extreme eigenvalues of the perturbed matrix).
- Differences of solutions keep one sign inside, with one exception: for [[2,.7],[.7,1]], profile against tilted data, the sign changes within about 0.55 of the artificial far end. The two far-end data cross there, the location moves with the
  far end (s=8.45 for L=9, s=11.45 for L=12), and it is stable under grid refinement. It is not a counterexample.
- The exact isotropic solution is reproduced with maximum error 6.7e−5.

`check.py` was read and rerun: the output agrees with PROOF.md §9 (two `True` lines, −0.644 and 0.715, slopes 0.664, 0.674 and 0.685, 0.695). Its part 4 is a weak test (short strip), and the author says it is exploratory.

## 5. Priority

- **Maz'ya–Slutskiĭ, Asymptot. Anal. 39 (2004)** (author PDF `article2.pdf`; introduction read, the rest only searched for theorem statements). It constructs an asymptotic solution Λlog(1/r)+C+Z(θ)+boundary layers near a corner, with Λ the unique positive number for
  which the angular problem is solvable, and C arbitrary. It also contains the isotropic constant case with its classification (Example, (0.8)). It says "We do not investigate the solvability". So the form of the expansion is theirs; existence and classification of true solutions are not.
  PROOF.md credits this.
- **Unread and worth checking:** Maz'ya–Slutskiĭ say that [12] = Maz'ya, Mitt. Math. Ges. DDR 1 (1975) 26–92, and [13] = Maz'ya–Plamenevskiĭ, Uspekhi Mat. Nauk 37:4 (1982) 101 (one page, Dirichlet problem with strong
  singularities at corner points), give results "relating some special equations of the type we investigate" *without proofs*. Neither text was found. They cannot contain a published proof of the present problem as Maz'ya sees it, since he lists
  it as open in 2018, but PROOF.md should cite them as possible prior announcements.
- **Maz'ya, "Strong singularities…" (LNM, 2023, pp. 499–503)**: only the abstract was seen; it says that a *conjecture* on this problem "is formulated". This suggests the problem was still open then.
- **Kozlov–Maz'ya (1999)** treat the Neumann problem at an angle, not this one.
- **Bidaut-Véron–Garcia-Huidobro–Véron (arXiv 1412.4613)**: −Δ_p u+|∇u|^q=0 with q<p; for p=2 this excludes q=2, and the gradient term has the opposite sign (absorption). From the abstract and search extracts, neither it nor Marcus–Nguyen or Nguyen–Véron covers
  the present equation, isotropic or not. The full papers were not read. The isotropic constant case is elementary by Hopf–Cole.
- **Earlier notes in this repository** (`research/major-open-problems-2026-12-16/analysis/mazya-riccati-*.md`) already state existence for every C, the κ formula and uniqueness within a uniform profile. What is new relative to them is the classification of all solutions. These notes were not refereed.
- Searches: web, web search restricted to hexagonmath.org/Zenodo/arXiv/preprints.org, OpenAlex (the 59 listed citing works, by title, and three searches), zbMATH Open (three queries), Crossref, arXiv API (one query, no hits). No earlier or
  competing solution was found. Not reached: the IOS Press page (403) and the Springer chapter (login redirect). Novelty is therefore provisional.

## 6. Minor remarks (no effect on the verdict)

1. §8.2: say explicitly that statement 3's bounds are first obtained for l≠c and that Lemma 7 is used with c(s)→l−c<0 (or c−l<0).
2. §6.6, third case: write out the bound u_n ≤ C_ρλ_nY instead of referring to "the argument of 3.4".
3. §1.2: state that A Lipschitz on Ω̄ suffices; it makes clear where smoothness is used.
4. §9: the literature paragraph could cite the author PDF of Maz'ya–Slutskiĭ and its isotropic example.

## 7. Not checked

- The cited standard theorems (Kellogg–Warschawski, Fefferman–Stein, Harnack, Schauder/W^{2,q}, Leray–Schauder) were taken as known; their hypotheses were checked as used here.
- No formal or interval-arithmetic verification. The full texts named as unread in §5. The earlier repository notes.
