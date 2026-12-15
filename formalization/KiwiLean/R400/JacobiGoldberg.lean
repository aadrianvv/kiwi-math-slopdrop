module

public import KiwiLean.R400.JacobiIdentification
public import KiwiLean.R400.StripGeometry

@[expose] public section

/-!
# Connect the Jacobi identity to the exact Goldberg sample kernels

The source uses theta3 for t = 1 and theta2 otherwise. The first
specialization of the Jacobi identity, z = 1, gives coefficient two
at positive squares; the second, z = q, pairs m and -m-1 and gives
the pronic support after the quarter-power prefactor. This consumes the
same untruncated coefficient functions as the executable checker.
-/

namespace KiwiLean.R400.JacobiGoldberg

open IntervalReplay SampleD JacobiProduct StripAmplitude JacobiNormalization JacobiIdentification
noncomputable section

private theorem summable_mode (t : ℕ) {q : ℂ} (hq : ‖q‖ < 1) :
    Summable (modeTerm (thetaCoefficient t) q) := by
  have geom := (summable_geometric_of_lt_one (norm_nonneg q) hq).mul_left (2 : ℝ)
  refine geom.of_norm_bounded fun n => ?_
  have hc : (thetaCoefficient t n : ℝ) ≤ 2 := by exact_mod_cast thetaCoefficient_le_two t n
  rw [modeTerm, norm_mul, norm_pow, Complex.norm_natCast]
  exact mul_le_mul_of_nonneg_right hc (pow_nonneg (norm_nonneg q) _)

private theorem square_support (q : ℂ) :
    Function.support (modeTerm (thetaCoefficient 1) q) ⊆ Set.range fun n : ℕ => n * n := by
  intro n hn
  by_contra missing
  have nz : n ≠ 0 := by
    rintro rfl
    exact missing ⟨0, by simp⟩
  have h : thetaCoefficient 1 n ≠ 2 := by
    intro v
    obtain ⟨m, hm⟩ := (thetaCoefficient_first n nz).mp v
    exact missing ⟨m, hm⟩
  have zero : thetaCoefficient 1 n = 0 := by
    unfold thetaCoefficient at h ⊢
    simp only [ite_eq_right nz] at h ⊢
    split <;> simp_all
  exact hn (by simp [modeTerm, zero])

private theorem powerSeries_square {q : ℂ} (hq : ‖q‖ < 1) :
    powerSeries (thetaCoefficient 1) q =
      1 + 2 * ∑' n : ℕ, q ^ ((n + 1) * (n + 1)) := by
  have inj : Function.Injective (fun n : ℕ => n * n) := by
    simpa only [pow_two] using Nat.pow_left_injective (n := 2) (by decide)
  have sums : Summable (fun n : ℕ => modeTerm (thetaCoefficient 1) q (n * n)) :=
    (summable_mode 1 hq).comp_injective inj
  unfold powerSeries
  rw [← inj.tsum_eq (square_support q), sums.tsum_eq_zero_add, ← tsum_mul_left]
  have head : modeTerm (thetaCoefficient 1) q (0 * 0) = 1 := by simp [modeTerm, thetaCoefficient]
  rw [head]
  congr 1
  apply tsum_congr
  intro n
  have coeff : thetaCoefficient 1 ((n + 1) * (n + 1)) = 2 :=
    (thetaCoefficient_first _ (by positivity)).mpr ⟨n + 1, rfl⟩
  simp [modeTerm, coeff]

private theorem powerSeries_pronic (t : ℕ) (second : t ≠ 1) (q : ℂ) :
    powerSeries (thetaCoefficient t) q = ∑' n : ℕ, q ^ (n * (n + 1)) := by
  have injective : Function.Injective (fun n : ℕ => n * (n + 1)) := by
    apply StrictMono.injective
    apply strictMono_nat_of_lt_succ
    intro n
    change n * (n + 1) < (n + 1) * (n + 1 + 1)
    nlinarith
  have support : Function.support (modeTerm (thetaCoefficient t) q) ⊆
      Set.range fun n : ℕ => n * (n + 1) := by
    intro n hn
    by_contra missing
    have h : thetaCoefficient t n ≠ 1 := by
      intro v
      obtain ⟨m, hm⟩ := (thetaCoefficient_second t n second).mp v
      exact missing ⟨m, hm⟩
    have zero : thetaCoefficient t n = 0 := by
      unfold thetaCoefficient at h ⊢
      simp only [ite_eq_right second] at h ⊢
      split <;> simp_all
    exact hn (by simp [modeTerm, zero])
  unfold powerSeries
  rw [← injective.tsum_eq support]
  apply tsum_congr
  intro n
  have term := (thetaCoefficient_second t _ second).mpr ⟨n, rfl⟩
  simp [modeTerm, term]

private def logNome (τ : ℂ) : ℂ := Complex.I * (Real.pi : ℂ) * τ

private theorem logNome_neg {τ : ℂ} (h : τ ∈ upper) : (logNome τ).re < 0 := by
  change 0 < τ.im at h
  have hp := mul_pos Real.pi_pos h
  simpa [logNome, Complex.mul_re, Complex.mul_im] using (neg_lt_zero.mpr hp)

private theorem pronic_bilateral {τ : ℂ} (h : τ ∈ upper) :
    bilateralTheta (logNome τ) (exactNome τ) =
      2 * ∑' n : ℕ, exactNome τ ^ (n * (n + 1)) := by
  let L := logNome τ
  let f : ℤ → ℂ := fun j => Complex.exp (((j : ℂ) ^ 2 + (j : ℂ)) * L)
  have term (j : ℤ) : bilateralTerm L (exactNome τ) j = f j := by
    change Complex.exp ((j : ℂ) ^ 2 * L) * Complex.exp L ^ j = _
    rw [← Complex.exp_int_mul, ← Complex.exp_add]
    unfold f
    congr 1
    ring
  have hsum : Summable f := by
    apply (hasSum_jacobiTheta₂_term (τ / 2) h).summable.congr
    intro j
    unfold jacobiTheta₂_term f L logNome
    congr 1
    ring
  change (∑' j : ℤ, bilateralTerm L (exactNome τ) j) = _
  rw [tsum_congr term, ← tsum_nat_add_neg_add_one hsum, ← tsum_mul_left]
  apply tsum_congr
  intro n
  have pos : f n = exactNome τ ^ (n * (n + 1)) := by
    change _ = Complex.exp L ^ _
    rw [← Complex.exp_nat_mul]
    unfold f
    push_cast
    congr 1
    ring
  have neg : f (-( (n : ℤ) + 1)) = f n := by
    unfold f
    push_cast
    congr 1
    ring
  rw [neg, pos, two_mul]

private theorem square_bilateral {τ : ℂ} (h : τ ∈ upper) :
    bilateralTheta (logNome τ) 1 = powerSeries (thetaCoefficient 1) (exactNome τ) := by
  have hq : ‖exactNome τ‖ < 1 := by rw [norm_nome]; exact radius_lt_one h
  rw [powerSeries_square hq]
  have bilateral_eq : bilateralTheta (logNome τ) 1 = jacobiTheta τ := by
    unfold bilateralTheta jacobiTheta
    apply tsum_congr
    intro j
    rw [bilateralTerm, one_zpow, mul_one]
    unfold logNome
    congr 1
    ring
  rw [bilateral_eq, jacobiTheta_eq_tsum_nat h]
  congr 2
  apply tsum_congr
  intro j
  rw [exactNome, ← Complex.exp_nat_mul]
  push_cast
  congr 1
  ring

private theorem product_first (τ : ℂ) : JacobiProductAt (logNome τ) 1 = thetaProduct 1 τ := by
  simp [JacobiProductAt, evenFactor, plusFactor, logNome, thetaProduct, thetaPrefactor,
    factorProduct, factor, evenExponent, plusExponent, exactNome, Nat.mul_add, pow_two,
    sub_eq_add_neg]

private theorem product_second_aux (L : ℂ) (hq : ‖Complex.exp L‖ < 1) :
    JacobiProductAt L (Complex.exp L) =
      2 * ((∏' n : ℕ, evenFactor L n) * (∏' n : ℕ, (1 + Complex.exp L ^ (2 * n + 2))) ^ 2) := by
  let q : ℂ := Complex.exp L
  have qnz : q ≠ 0 := Complex.exp_ne_zero _
  have hpos (n : ℕ) : plusFactor L q n = 1 + q ^ (2 * n + 2) := by
    change 1 + q * q ^ (2 * n + 1) = _
    congr 1
    exact (pow_succ' q (2 * n + 1)).symm
  have hneg (n : ℕ) : plusFactor L q⁻¹ n = 1 + q ^ (2 * n) := by
    change 1 + q⁻¹ * q ^ (2 * n + 1) = _
    rw [pow_succ', ← mul_assoc, inv_mul_cancel₀ qnz, one_mul]
  have split : (∏' n : ℕ, plusFactor L q⁻¹ n) =
      plusFactor L q⁻¹ 0 * (∏' n : ℕ, plusFactor L q⁻¹ (n + 1)) :=
    tprod_eq_zero_mul' (f := plusFactor L q⁻¹) (plusFactor_tail_multipliable L q⁻¹ 1 hq)
  have beginAt (n : ℕ) : plusFactor L q⁻¹ (n + 1) = 1 + q ^ (2 * n + 2) := by
    rw [hneg]
    congr 2
  have initial : plusFactor L q⁻¹ 0 = 2 := by rw [hneg]; norm_num
  unfold JacobiProductAt
  change (∏' n : ℕ, evenFactor L n) * ((∏' n : ℕ, plusFactor L q n) *
    (∏' n : ℕ, plusFactor L q⁻¹ n)) = _
  rw [split, initial]
  simp_rw [beginAt, hpos]
  change (∏' n : ℕ, evenFactor L n) * ((∏' n : ℕ, (1 + q ^ (2 * n + 2))) *
    (2 * ∏' n : ℕ, (1 + q ^ (2 * n + 2)))) =
      2 * ((∏' n : ℕ, evenFactor L n) * (∏' n : ℕ, (1 + q ^ (2 * n + 2))) ^ 2)
  ring

/-- The formerly explicit JacobiSeriesIdentity input is now derived
for exactly the two kernels used by R400, not just a normalized
abstract theta function. -/
theorem jacobiSeriesIdentity (t : ℕ) : JacobiSeriesIdentity t := by
  intro τ h
  have negative := logNome_neg h
  by_cases first : t = 1
  · subst t
    have identity := jacobiTriple_at_exp (logNome τ) 0 negative
    rw [Complex.exp_zero, square_bilateral h, product_first] at identity
    unfold thetaSeries
    simp [thetaPrefactor, identity]
  · have exactQ : Complex.exp (logNome τ) = exactNome τ := rfl
    have hq : ‖Complex.exp (logNome τ)‖ < 1 := by
      rw [Complex.norm_exp, Real.exp_lt_one_iff]
      exact negative
    have identity := jacobiTriple_at_exp (logNome τ) (logNome τ) negative
    rw [product_second_aux _ hq, exactQ, pronic_bilateral h] at identity
    have base : (∏' n : ℕ, evenFactor (logNome τ) n) *
          (∏' n : ℕ, (1 + exactNome τ ^ (2 * n + 2))) ^ 2 =
        ∑' n : ℕ, exactNome τ ^ (n * (n + 1)) :=
      (mul_left_cancel₀ (by norm_num : (2 : ℂ) ≠ 0) identity)
    unfold thetaSeries thetaProduct
    rw [powerSeries_pronic t first]
    congr 1
    simpa [factorProduct, factor, evenExponent, plusExponent, first, evenFactor, logNome, exactNome,
      Nat.mul_add, sub_eq_add_neg] using base.symm

/-- The actual 3000 input to FourierStrip. The analytic D still has
to be identified with the existing exact series formula; neither
Jacobi's identity nor Möbius geometry is now assumed. -/
theorem pointwiseStrip_of_seriesAgreement (t : ℕ) {ell : ℝ}
    (nonneg : 0 ≤ ell) (value : Real.cosh ell = 5)
    (D : ℂ → ℂ) (periodic : StripFourier.VerticallyPeriodic D)
    (agrees : Set.EqOn D (seriesFormula t ell) centralRectangle) :
    StripFourier.PointwiseStripBound D :=
  StripGeometry.pointwiseStrip_of_jacobiIdentity t nonneg value D periodic agrees (jacobiSeriesIdentity t)

end
end KiwiLean.R400.JacobiGoldberg
