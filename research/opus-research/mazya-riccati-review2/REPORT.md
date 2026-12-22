# Second independent referee report on `mazya-riccati/PROOF.md` (Maz'ya 2018, §6.8)

AI-generated referee report, not peer reviewed. The referee did not write the proof and edited nothing in the `mazya-riccati` or `mazya-riccati-review` folders.
The first referee's report was opened only after every verdict in the table below had been reached.

## Overall verdict: CORRECT. No mathematical gap found.

One wording error (R1 below) and some places that deserve an extra line. None affects a proof. This is a reading by hand supported by floating-point tests, not a formal verification.

## 1. Status of each statement

"Rederived" = I obtained the statement by my own computation or a complete argument in the constant-coefficient/half-plane case, then compared.
"Followed" = I checked each step of the author's argument, including every boundary piece of every comparison, and agree.

| Statement | Status | What was attacked |
|---|---|---|
| 1.1 u ≥ 0; bounded ⇒ 0 | rederived | See §2: no growth information is used |
| 1.2 half-strip, matrix Q | rederived | Conformal factor cancels; \|Q−Q₀\| ≤ Ce^{−s}; Q₀ at both edges has θθ-entry b |
| Lemma 2, κ and φ | rederived + numerics | Full-period integral 2π/√((1+Mλ₁)(1+Mλ₂)); M=0 excluded; uniqueness only for M ≥ 0 (ℓ(Y) has M=−1/b) |
| 3.1 composition, 3.2 log-sums | rederived | Signs in all four cases; D=1+a(e^{γu}−1) ≥ 1 for u ≥ 0 |
| 3.3 gradient bound | rederived | Uses 2\|D²u\|² ≥ (Δu)² (dimension 2) and ellipticity; no bound on u |
| 3.4 (i)–(iii) Carleson, edge | followed | Zero extension is subharmonic and usc; small power q makes the crude bound integrable; m=−∞ allowed |
| (4.1), Lemma 4 | rederived (4.1), followed (lemma) | All faces and the corners (±1,0): there limsup V ≤ m' ≤ S, whatever U_± does |
| 5A Liouville, V→−∞ | followed; barriers rederived | L₀Y^{−1/2}=−¼Y^{−5/2}<0, so no edge datum for g is needed although the drift 2/Y is critical. Contraction factor depends only on the initial oscillation, so iteration from arbitrarily large scales is legitimate |
| 5B Liouville, V=0 on ∂ℍ | followed | Two-sided bound on a_R; w→0 at Y→0 and Y→∞, so sup is attained after translation |
| 6.1, 6.2 | rederived / followed | Quasi-convexity of H plus H→∞ gives eventual monotonicity; compactness and translation invariance of 𝒦 |
| 6.3 | followed | Lemma 4(A) on boxes that avoid the origin; constants independent of V∈𝒦 |
| 6.4 wedge barrier | rederived | Needs b_θ ≥ 1, aδ ≤ 1; both supplied where used |
| 6.5 𝒦={U} | followed, second pass made | See §2 |
| 6.6 edge gradient control | followed, second pass made | Three cases exhaustive; third case written out by me in §2 |
| Edge fields, Lemma 7 | followed, second pass made | Order of choice δ → η → S → s* → ε consistent; K may depend on η but not on s* |
| 7.1 barriers | rederived | γ does not depend on k, only S₀ does; case t<0 checked separately |
| 7.2 limit C(u) finite | followed | Direction of each comparison, slice s=s₁, edges, and l→∞ limit in both exclusions |
| 8.1 order, uniqueness | rederived from Lemma 7 | |
| 8.2 bounds, (8.1) | rederived | Strict l≠c, then l→c; equality in the isotropic case |
| 8.3 Dirichlet problem | followed | Bounds uniform in σ as σ→0 |
| 8.4, 8.5 existence for every C | followed | See §2 |

No entry is "could not verify" or "wrong". Standard cited theorems (Kellogg–Warschawski, Fefferman–Stein, Harnack, Schauder/W^{2,q}, Leray–Schauder) were taken as known, with hypotheses checked as used.

## 2. The points where I expected an error

**Sign and class.** The argument needs no control of u on a small arc at O. The function min(e^{μu},1) is superharmonic and lies in (0,1] however negative u is, so ε log(D/|x−O|) handles O. Only then is growth discussed.
Growth faster than logarithmic (r^{−ε}) is excluded by 3.3, |∇u| ≤ C/dist with no hypothesis on size. Blow-up along tangential directions is excluded by 3.4(i). Oscillation is excluded by monotonicity of H plus Harnack-type control H ≤ g+C.

**Prop. 6.5.** The supremum of V_s could a priori be approached at the edges, where 𝒦 has no compactness. The argument excludes this for difference quotients D_h, which are bounded: θ^{−1/2} is a supersolution since θb_θ→2 uniformly over 𝒦,
and 3/2 is enough. So no edge datum on D_h is assumed. After that the maximising sequence has θ_n∈[δ,π−δ]; translation and compactness of 𝒦 give attainment. The regular profile has M=−1/b<0 and is excluded because max_θV is
nondecreasing, inherited from H. The infimum is handled by the same argument and not by a different one, so V_s≡κ.

**Lemma 6.6, third case (λ_n=u(x_n)→0), in full.** On |X|,Y ≤ 2ρ: ∇u_n→0 and |∇u_n| ≤ C/Y; a Harnack chain of O(1+log 1/Y) balls gives u_n ≤ CY^{−N}λ_n. The zero extension of (e^{Λu_n}−1)/λ_n is subharmonic and
≤ C|Y|^{−N}, so it is bounded on the smaller box by the small-power mean value inequality, hence ≤ C_ρY by comparison with a harmonic function. So u_n/λ_n has a positive harmonic limit vanishing on ∂ℍ, which is Y. This is consistent with the explicit family,
where the case corresponds to θ ≪ e^{−s}/a.

**Lemma 7: why equal non-tangential constants force equality.** The non-tangential expansion is false by a constant in the layers θ~e^{−s}, so (6.2) alone says nothing about w=u₁−u₂ there. The lemma does not use the expansion in the layer. It uses only that w=0 on
the edge, that w is controlled at θ=δ, and that the drift points away from the edge (6.6). This closes.

**C→−∞.** Existence is parametrised by the value t=u(p)∈(0,∞), not by C. Surjectivity onto ℝ follows from (8.1): as t₁→0 with t₂ fixed, the ratio (e^{Λt₂}−1)/(e^{Λt₁}−1)→∞, so 𝒞(t₁)→−∞. No separate construction of "small mass" solutions is needed.

**Orientation of the tangent.** κ is independent of it: the phase ψ runs over exactly 2π, so the integral in (2.2) sees only the eigenvalues. For A=diag(α,β) the formula is (1+κα(O))(1+κβ(O))=4 for every tangent direction. The profile φ does depend on the tangent (R1).

## 3. Remarks (wording only)

- **R1 (§0, Setting).** "φ … depends only on A(O)" is inaccurate. φ depends on A₀=RᵀA(O)R, that is, on A(O) **and the direction of the tangent at O** (through b=(A₀)₂₂ and F₀). Repair: "depends only on A(O) and the tangent direction at O". κ depends only on the eigenvalues, as stated.
- **R2 (6.6, third case).** Insert the few lines given in §2 above in place of "the argument of 3.4(i),(ii)".
- **R3 (Lemma 4, upper bound).** Say explicitly that at the corner points (±1,0) the comparison is V→bottom value ≤ m' ≤ S, since U_± has no limit there.
- **R4 (scope).** The class C²(Ω)∩C(Ω̄∖{O}) is an interpretation, as the author says. It matters: for weak W^{1,2} solutions the equation admits interior singularities such as log log(1/r) (α=β=1), so the theorem should not be quoted for weak solutions.

## 4. Tests

Commands (floating point, exploratory): `python tests_explicit.py`; `python tests_pde.py 0|1|2`.

**κ under rotation.** Shooting on the equation for φ' itself (not the phase ODE), five orientations each: eigenvalues (1,4) give 0.44300047 every time (formula 0.443000468); (0.3,7) give 0.37129958 every time (formula 0.371299577).
By contrast, putting the diagonal entries in the boundary frame at 45° into the formula would give 0.400.

**Explicit isotropic family** u=c⁻¹log(1+ae^s sin θ), a from 10⁻⁶ to 10³. No statement is violated: θ|∇u| ≤ 0.924 uniformly in a; H=g; Lemma 4(B) deviations stay in [−0.27, 0.41] uniformly in a; u_s/u_θ=tan θ; min of u_θ over θ<0.01 grows with s as 6.6 requires;
the difference of two members has its maximum at the middle angle. At θ=e^{−s}/a the non-tangential profile is off by c⁻¹log 2, and PROOF.md makes no claim there.

**Half-strip PDE** (finite differences and Newton, Mercator variable log tan(θ/2) resolving θ down to 10⁻⁷, u=0 at s=0, length L=9, eigenvalues 0.6 and 2.4). Calibration against the exact solution: error 1.5e−2 → 3.7e−3 on halving the mesh (second order).
Case 1: diagonal, constant. Case 2: rotated 40°, variable coefficients.

| Test | Case 1 | Case 2 |
|---|---|---|
| (a) g−κs at s=3,5,7 (data A) | 0.879, 0.876, 0.875 | 0.898, 0.859, 0.852 |
| (a) sup over middle angles of \|u−g−φ\| at s=3,5,6 (data A) | 0.002, 0.003, 0.003 | 0.195, 0.032, 0.018 |
| (b) oscillation over middle angles of u_A−u_B at s=3,5,6 | 0.84, 0.33, 0.14 | 1.42, 0.95, 0.59 |
| (c) constants matched at s=5, far-end data differing by 3.6: sup\|u_A−u_B\| for s≤5, 4, 2 | 9.9e−3, 3.7e−3, 5.6e−4 | 1.3e−2, 4.7e−3, 5.2e−4 |
| (c) same with data C, far-end difference 2.6 | 1.4e−2, 5.2e−3, 7.4e−4 | 1.7e−2, 6.1e−3, 7.2e−4 |
| (d) ordering within the family A as the amplitude grows | strict | strict |
| bounds (8.1), four pairs | hold | hold |
| u(p) and estimated C, smallest amplitude | 0.0024, −4.48 | 0.0026, −4.48 |

Limits of these tests. In (b) the decay is slow because u_B has small mass (u(p)≈0.04), so it enters the logarithmic regime only at larger s; the trend agrees with the theorem but s=6 is far from the limit. For the untuned pair B, C, whose constants nearly agree, the difference changes sign
on s≤6; ordering is not expected in a strip truncated at L=9 with crossing far-end data, so this neither supports nor contradicts 8.1. A first version of the script used far-end data twice as steep and a cutoff at log tan(θ/2)=±13: Newton did not converge for those data and the cutoff error
dominated the calibration. Those numbers were discarded, the data and cutoff were replaced, and the table comes from the revised script. For amplitudes above 1.5 Newton was not reliable (one failure at amplitude 4 or 16), so larger C was not tested numerically.

## 5. Literature

Maz'ya–Slutskiĭ, *Asymptotic solution to the Dirichlet problem for a two-dimensional Riccati's type equation near a corner point*, Asymptot. Anal. 39 (2004) 169–185 (author PDF `article2.pdf`, extracted text; introduction read, the rest scanned for its statements). It treats a more general equation with matrices k_ij(x,U), m_ij(x,U) near a corner
and constructs an *asymptotic solution*, meaning a function whose residual is O(D^{ε−2}) with D=dist(x,∂G). It says "We do not investigate the solvability of problem (0.1), (0.2)". Its Lemma 1 gives a unique positive constant for which the angular problem is solvable, and its Theorem 1 is the residual estimate.
The isotropic constant case is classified there as an example. So it does not prove existence, uniqueness or asymptotics of actual solutions, and PROOF.md describes it fairly. The IOS Press page returned 403 and was not pursued. No further novelty search was made.

## 6. Comparison with the first referee

Read at the end. We agree on every lemma and on the overall verdict. The only addition of substance here is R1, which that report does not mention; R2 repeats its remark 2. Its note about two older announcements without proofs (Maz'ya 1975; Maz'ya–Plamenevskiĭ 1982, cited in the 2004 paper) is worth following up before any novelty claim.

## 7. Not checked

Proofs of the cited standard theorems; the earlier notes in this repository; novelty beyond §5; any interval-arithmetic or formal verification.
Both referees and the author are AI systems, so agreement among them is weaker evidence than review by a human specialist in elliptic PDE.
