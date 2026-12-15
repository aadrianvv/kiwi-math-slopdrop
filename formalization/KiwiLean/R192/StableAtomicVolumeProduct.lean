import KiwiLean.R192.StableAtomicVolumes

/-! # The exact atomic volume-product bound from the opposite moment estimate -/

namespace KiwiLean.R192.StableAtomicVolumeProduct

open MeasureTheory Matrix
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicPolarChangeOfVariables
  KiwiLean.R192.GaussianLaplaceMixture KiwiLean.R192.StableAtomicMatrix
  KiwiLean.R192.StableAtomicVolumes KiwiLean.R192.PositiveStableLaw
open scoped ENNReal BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

theorem normalized_atomic_volume_product_eq_moments [Nonempty (Fin n)] [Nonempty ι] [DecidableEq ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hp : 1 < 2 * α) :
    let p := 2 * α
    let q := p / (p - 1)
    (ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / p)) *
        volume {x : Euclidean n | potential p a x < 1}) *
      (ENNReal.ofReal (p ^ n * Real.Gamma (1 + (n : ℝ) / q)) *
        volume {x : Euclidean n | polarPotential p a x < 1}) =
      (ENNReal.ofReal ((Real.pi * (p * (p - 1) / α)) ^ n)) *
      ((∫⁻ s : ι → ℝ, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α)) *
      (∫⁻ s : ι → ℝ, ENNReal.ofReal (Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α))) := by
  dsimp only
  rw [stable_atomic_primal_volume a span hα hα₁,
    stable_atomic_polar_volume a nonzero span hα hα₁ hp]
  let μ := Measure.pi (fun _ : ι => stableLaw α)
  let πpow := Real.pi ^ ((n : ℝ) / 2)
  let C := ((2 * α) * ((2 * α) - 1) / α) ^ n
  let D (s : ι → ℝ) := Real.sqrt (atomicMatrix a s).det
  have hp0 : 0 < 2 * α := zero_lt_one.trans hp
  have hC : 0 ≤ C := by positivity
  have hπ : 0 ≤ πpow := Real.rpow_nonneg Real.pi_pos.le _
  change (∫⁻ s, ENNReal.ofReal (πpow / D s) ∂μ) *
      (ENNReal.ofReal C * ∫⁻ s, ENNReal.ofReal (πpow * D s) ∂μ) =
      ENNReal.ofReal ((Real.pi * ((2 * α) * (2 * α - 1) / α)) ^ n) *
        ((∫⁻ s, ENNReal.ofReal (1 / D s) ∂μ) * (∫⁻ s, ENNReal.ofReal (D s) ∂μ))
  have hd (s : ι → ℝ) : πpow / D s = πpow * (1 / D s) := by simp [div_eq_mul_inv]
  simp_rw [hd, ENNReal.ofReal_mul hπ]
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
    lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  have hconst : ENNReal.ofReal ((Real.pi * ((2 * α) * (2 * α - 1) / α)) ^ n) =
      ENNReal.ofReal πpow * ENNReal.ofReal C * ENNReal.ofReal πpow := by
    rw [← ENNReal.ofReal_mul hπ, ← ENNReal.ofReal_mul (mul_nonneg hπ hC)]
    congr 1
    have hπsq : πpow * πpow = Real.pi ^ n := by
      unfold πpow
      rw [← Real.rpow_add Real.pi_pos, show (n : ℝ) / 2 + (n : ℝ) / 2 = (n : ℝ) by ring,
        Real.rpow_natCast]
    rw [mul_pow, show πpow * C * πpow = (πpow * πpow) * C by ring, hπsq]
  rw [hconst]
  ac_rfl

theorem atomic_volume_product_of_moments [Nonempty (Fin n)] [Nonempty ι] [DecidableEq ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α B : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hp : 1 < 2 * α) (_hB : 0 ≤ B)
    (moment : ENNReal.ofReal (B ^ n) ≤
      (∫⁻ s : ι → ℝ, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α)) *
      (∫⁻ s : ι → ℝ, ENNReal.ofReal (Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α))) :
    let p := 2 * α
    let q := p / (p - 1)
    ENNReal.ofReal ((Real.pi * (p * (p - 1) / α) * B) ^ n) ≤
      (ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / p)) *
        volume {x : Euclidean n | potential p a x < 1}) *
      (ENNReal.ofReal (p ^ n * Real.Gamma (1 + (n : ℝ) / q)) *
        volume {x : Euclidean n | polarPotential p a x < 1}) := by
  dsimp only
  rw [normalized_atomic_volume_product_eq_moments a nonzero span hα hα₁ hp]
  have hC : 0 < (Real.pi * (2 * α * (2 * α - 1) / α)) ^ n :=
    pow_pos (mul_pos Real.pi_pos (div_pos (mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)) hα)) _
  rw [mul_pow, ENNReal.ofReal_mul hC.le]
  gcongr

theorem atomic_volume_product_strict_of_moments [Nonempty (Fin n)] [Nonempty ι] [DecidableEq ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α B : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hp : 1 < 2 * α) (_hB : 0 ≤ B)
    (moment : ENNReal.ofReal (B ^ n) <
      (∫⁻ s : ι → ℝ, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α)) *
      (∫⁻ s : ι → ℝ, ENNReal.ofReal (Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α))) :
    let p := 2 * α
    let q := p / (p - 1)
    ENNReal.ofReal ((Real.pi * (p * (p - 1) / α) * B) ^ n) <
      (ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / p)) *
        volume {x : Euclidean n | potential p a x < 1}) *
      (ENNReal.ofReal (p ^ n * Real.Gamma (1 + (n : ℝ) / q)) *
        volume {x : Euclidean n | polarPotential p a x < 1}) := by
  dsimp only
  rw [normalized_atomic_volume_product_eq_moments a nonzero span hα hα₁ hp]
  have hC : 0 < (Real.pi * (2 * α * (2 * α - 1) / α)) ^ n :=
    pow_pos (mul_pos Real.pi_pos (div_pos (mul_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)) hα)) _
  rw [mul_pow, ENNReal.ofReal_mul hC.le]
  simpa only [mul_comm] using ENNReal.mul_lt_mul_left
    (ENNReal.ofReal_pos.mpr hC).ne' ENNReal.ofReal_ne_top moment

end
end KiwiLean.R192.StableAtomicVolumeProduct
