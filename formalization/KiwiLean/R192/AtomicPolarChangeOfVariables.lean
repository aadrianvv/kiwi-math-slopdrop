module

public import KiwiLean.R192.AtomicExceptionalImage

@[expose] public section

/-! # The polar change of variables without dropping exceptional strata -/

namespace KiwiLean.R192.AtomicPolarChangeOfVariables

open Matrix MeasureTheory Set
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicPolarSupport
  KiwiLean.R192.AtomicGradientGeometry KiwiLean.R192.AtomicGradientSurjective
  KiwiLean.R192.AtomicHessianMatrix KiwiLean.R192.AtomicGradientChangeOfVariables
  KiwiLean.R192.AtomicExceptionalImage
open scoped ENNReal InnerProductSpace BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

def polarGauge (p : ℝ) (a : ι → Vec n) (y : Vec n) : ℝ :=
  sSup ((fun z => ⟪y, z⟫_ℝ) '' {z | potential p a z ≤ 1})

omit [DecidableEq ι] in
theorem polarGauge_gradient {p : ℝ} (hp : 1 < p) (a : ι → Vec n) (x : Vec n)
    (positive : 0 < potential p a x) :
    polarGauge p a (gradient p a x) = p * (potential p a x) ^ ((p - 1) / p) :=
  (gradient_polar_support hp a x positive).csSup_eq

def polarPotential (p : ℝ) (a : ι → Vec n) (y : Vec n) : ℝ :=
  (polarGauge p a y) ^ (p / (p - 1))

omit [DecidableEq ι] in
theorem polarPotential_gradient {p : ℝ} (hp : 1 < p) (a : ι → Vec n) (x : Vec n)
    (positive : 0 < potential p a x) :
    polarPotential p a (gradient p a x) =
      p ^ (p / (p - 1)) * potential p a x := by
  have hp0 : 0 < p := zero_lt_one.trans hp
  unfold polarPotential
  rw [polarGauge_gradient hp a x positive,
    Real.mul_rpow hp0.le (Real.rpow_nonneg positive.le _), ← Real.rpow_mul positive.le]
  have hpexp : (p - 1) / p * (p / (p - 1)) = 1 := by
    field_simp [hp0.ne', (sub_pos.mpr hp).ne']
  rw [hpexp, Real.rpow_one]

theorem gradient_regular_image_conull [Nonempty (Fin n)] {p : ℝ} (hp : 1 < p)
    (a : ι → Vec n) (nonzero : ∀ i, a i ≠ 0) (span : Submodule.span ℝ (Set.range a) = ⊤) :
    volume (gradient p a '' regularSet a)ᶜ = 0 := by
  apply measure_mono_null _ (gradient_image_exceptional_null p a nonzero)
  intro y hy
  obtain ⟨x, rfl⟩ := gradient_surjective hp a span y
  refine ⟨x, ?_, rfl⟩
  intro hx
  exact hy ⟨x, hx, rfl⟩

set_option maxHeartbeats 800000 in
theorem polar_change_of_variables [Nonempty (Fin n)] [Nonempty ι]
    {p : ℝ} (hp : 1 < p) (a : ι → Vec n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) :
    (∫⁻ y : Vec n, ENNReal.ofReal
      (Real.exp (-(polarPotential p a y / p ^ (p / (p - 1)))))) =
    ∫⁻ x : Vec n, ENNReal.ofReal (hessianMatrix p a x).det *
      ENNReal.ofReal (Real.exp (-(potential p a x))) := by
  let g (y : Vec n) := ENNReal.ofReal
    (Real.exp (-(polarPotential p a y / p ^ (p / (p - 1)))))
  have h1 : volume.restrict (gradient p a '' regularSet a) = volume :=
    Measure.restrict_eq_self_of_ae_mem (gradient_regular_image_conull hp a nonzero span)
  have h2 : (volume : Measure (Vec n)).restrict (regularSet a) = volume :=
    Measure.restrict_eq_self_of_ae_mem (exceptional_null a nonzero)
  change (∫⁻ y, g y) = _
  conv_lhs => rw [← h1, gradient_change_of_variables_regular hp a span, h2]
  apply lintegral_congr_ae
  filter_upwards [show ∀ᵐ x : Vec n ∂volume, x ∈ regularSet a from exceptional_null a nonzero] with x hx
  have hx0 : x ≠ 0 := by
    intro e
    exact hx (Classical.choice (inferInstance : Nonempty ι)) (by simp [e])
  have hF := potential_pos_of_span (p := p) a span hx0
  have hd := (hessianMatrix_posDef hp a x hx (span := by
    let Q := (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).toLinearMap
    have hr : Set.range (fun i => WithLp.ofLp (a i)) = Q '' Set.range a := by
      rw [← Set.range_comp]
      rfl
    rw [hr, ← Submodule.map_span, span, Submodule.map_top]
    exact LinearMap.range_eq_top.mpr (WithLp.linearEquiv 2 ℝ (Fin n → ℝ)).surjective)).det_pos
  rw [abs_of_pos hd]
  unfold g
  rw [polarPotential_gradient hp a x hF, mul_div_cancel_left₀ _
    (Real.rpow_pos_of_pos (zero_lt_one.trans hp) _).ne']

end
end KiwiLean.R192.AtomicPolarChangeOfVariables
