import KiwiLean.R192.StableAtomicVolumeProduct
import KiwiLean.R192.HomogeneousClosedVolume

/-! # Exact normalization for the closed primal body and its signed polar -/
namespace KiwiLean.R192.AtomicClosedPolarVolume
open MeasureTheory Set Matrix
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicPolarChangeOfVariables
  KiwiLean.R192.AtomicPolarHomogeneity KiwiLean.R192.AtomicGradientSurjective
  KiwiLean.R192.AtomicPolarSupport
  KiwiLean.R192.GaussianLaplaceMixture KiwiLean.R192.StableAtomicMatrix
  KiwiLean.R192.StableAtomicVolumeProduct KiwiLean.R192.PositiveStableLaw
open scoped ENNReal InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι] [Nonempty (Fin n)]

def signedPolar (K : Set (Euclidean n)) : Set (Euclidean n) :=
  {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}

omit [DecidableEq ι] in
theorem signedPolar_eq_closed {p : ℝ} (hp : 1 < p) (a : ι → Euclidean n)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    signedPolar (ballGauge p a) = {y | polarPotential p a y ≤ 1} := by
  have hp0 := zero_lt_one.trans hp
  have hq := div_pos hp0 (sub_pos.mpr hp)
  obtain ⟨R, hR⟩ := exists_ballGauge_bound hp0 a span
  have hne : (ballGauge p a).Nonempty := by
    refine ⟨0, ?_⟩
    simp [ballGauge, potential, Real.zero_rpow hp0.ne']
  ext y
  have hb : BddAbove ((fun z => ⟪y, z⟫_ℝ) '' ballGauge p a) := by
    refine ⟨‖y‖ * R, ?_⟩
    rintro _ ⟨z, hz, rfl⟩
    exact (real_inner_le_norm y z).trans (mul_le_mul_of_nonneg_left (hR z hz) (norm_nonneg y))
  change (∀ x ∈ ballGauge p a, ⟪x, y⟫_ℝ ≤ 1) ↔ polarGauge p a y ^ (p / (p - 1)) ≤ 1
  have he : polarGauge p a y ^ (p / (p - 1)) ≤ 1 ↔ polarGauge p a y ≤ 1 := by
    simpa only [Real.one_rpow] using (Real.rpow_le_rpow_iff
      (polarGauge_nonneg_of_bound hp0 a hR y) zero_le_one hq)
  rw [he]
  constructor
  · intro h
    apply csSup_le (hne.image _)
    rintro _ ⟨z, hz, rfl⟩
    change ⟪y, z⟫_ℝ ≤ 1
    rw [real_inner_comm]
    exact h z hz
  · intro h x hx
    rw [real_inner_comm]
    exact (le_csSup hb ⟨x, hx, rfl⟩).trans h

omit [DecidableEq ι] in
theorem volume_signedPolar_eq_strict {p : ℝ} (hp : 1 < p) (a : ι → Euclidean n)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    volume (signedPolar (ballGauge p a)) = volume {y | polarPotential p a y < 1} := by
  rw [signedPolar_eq_closed hp a span]
  have hp0 := zero_lt_one.trans hp
  obtain ⟨R, hR⟩ := exists_ballGauge_bound hp0 a span
  apply HomogeneousClosedVolume.volume_closed_eq_strict (div_pos hp0 (sub_pos.mpr hp))
  intro c y hc
  unfold polarPotential
  rw [polarGauge_smul_of_bound hp0 a hR hc,
    Real.mul_rpow hc.le (polarGauge_nonneg_of_bound hp0 a hR y)]

omit [DecidableEq ι] [Nonempty (Fin n)] in
theorem volume_ballGauge_eq_strict {p : ℝ} (hp : 0 < p) (a : ι → Euclidean n) :
    volume (ballGauge p a) = volume {y | potential p a y < 1} :=
  HomogeneousClosedVolume.volume_closed_eq_strict hp _ (fun _c y hc => potential_smul p a hc y)

theorem atomic_closed_normalized_product [Nonempty ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hp : 1 < 2 * α) :
    let p := 2 * α
    let q := p / (p - 1)
    (ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / p)) * volume (ballGauge p a)) *
      (ENNReal.ofReal (p ^ n * Real.Gamma (1 + (n : ℝ) / q)) *
        volume (signedPolar (ballGauge p a))) =
      ENNReal.ofReal ((Real.pi * (p * (p - 1) / α)) ^ n) *
        ((∫⁻ s : ι → ℝ, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det)
          ∂Measure.pi (fun _ => stableLaw α)) *
        (∫⁻ s : ι → ℝ, ENNReal.ofReal (Real.sqrt (atomicMatrix a s).det)
          ∂Measure.pi (fun _ => stableLaw α))) := by
  intro p q
  rw [volume_ballGauge_eq_strict (zero_lt_one.trans hp), volume_signedPolar_eq_strict hp a span]
  exact normalized_atomic_volume_product_eq_moments a nonzero span hα hα₁ hp


/-- Equation (10) for the original closed body and its true signed polar. -/
theorem atomic_closed_eq10 [Nonempty ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α : ℝ} (hα : 0 < α) (hα₁ : α < 1)
    (hp : 1 < 2 * α) :
    let p := 2 * α
    let q := p / (p - 1)
    volume (ballGauge p a) * volume (signedPolar (ballGauge p a)) =
      ENNReal.ofReal ((2 * Real.pi * (p - 1) / p) ^ n /
        (Real.Gamma (1 + (n : ℝ) / p) * Real.Gamma (1 + (n : ℝ) / q))) *
      ((∫⁻ s : ι → ℝ, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α)) *
      (∫⁻ s : ι → ℝ, ENNReal.ofReal (Real.sqrt (atomicMatrix a s).det)
        ∂Measure.pi (fun _ => stableLaw α))) := by
  intro p q
  let Gp := Real.Gamma (1 + (n : ℝ) / p)
  let Gq := Real.Gamma (1 + (n : ℝ) / q)
  let D := Gp * (p ^ n * Gq)
  let N := (Real.pi * (p * (p - 1) / α)) ^ n
  let K := (2 * Real.pi * (p - 1) / p) ^ n
  let M :=
    (∫⁻ s : ι → ℝ, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det)
      ∂Measure.pi (fun _ => stableLaw α)) *
    (∫⁻ s : ι → ℝ, ENNReal.ofReal (Real.sqrt (atomicMatrix a s).det)
      ∂Measure.pi (fun _ => stableLaw α))
  let V := volume (ballGauge p a) * volume (signedPolar (ballGauge p a))
  have hp0 : 0 < p := zero_lt_one.trans hp
  have hq0 : 0 < q := div_pos hp0 (sub_pos.mpr hp)
  have hGp : 0 < Gp := Real.Gamma_pos_of_pos (by positivity)
  have hGq : 0 < Gq := Real.Gamma_pos_of_pos (by positivity)
  have hD : 0 < D := mul_pos hGp (mul_pos (pow_pos hp0 _) hGq)
  have hD0 : ENNReal.ofReal D ≠ 0 := (ENNReal.ofReal_pos.mpr hD).ne'
  have form : ENNReal.ofReal D * V = ENNReal.ofReal N * M := by
    change ENNReal.ofReal (Gp * (p ^ n * Gq)) * V = _
    rw [ENNReal.ofReal_mul hGp.le]
    exact (by dsimp only [V]; ac_rfl :
      (ENNReal.ofReal Gp * ENNReal.ofReal (p ^ n * Gq)) * V =
        (ENNReal.ofReal Gp * volume (ballGauge p a)) *
        (ENNReal.ofReal (p ^ n * Gq) * volume (signedPolar (ballGauge p a)))).trans
          (atomic_closed_normalized_product a nonzero span hα hα₁ hp)
  have hnum : N = K * p ^ n := by
    change (Real.pi * (p * (p - 1) / α)) ^ n = (2 * Real.pi * (p - 1) / p) ^ n * p ^ n
    rw [← mul_pow]
    congr 1
    dsimp [p]
    field_simp
  have hcoef : N / D = K / (Gp * Gq) := by
    rw [hnum]
    unfold D
    field_simp
  change V = ENNReal.ofReal (K / (Gp * Gq)) * M
  calc
    V = (ENNReal.ofReal D * V) / ENNReal.ofReal D := by
      rw [mul_comm, ENNReal.mul_div_cancel_right hD0 ENNReal.ofReal_ne_top]
    _ = (ENNReal.ofReal N * M) / ENNReal.ofReal D := by rw [form]
    _ = (ENNReal.ofReal N / ENNReal.ofReal D) * M := by simp only [div_eq_mul_inv]; ac_rfl
    _ = _ := by rw [← ENNReal.ofReal_div_of_pos hD, hcoef]

end
end KiwiLean.R192.AtomicClosedPolarVolume
