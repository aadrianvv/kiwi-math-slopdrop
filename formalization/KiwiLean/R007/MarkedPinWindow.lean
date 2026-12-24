import KiwiLean.R007.PinStability
import KiwiLean.R007.PinBoxOrder
/-! The finite pin approximation is uniform over all measurable internal
marks. The mark need not be a convex event (in particular no log-concavity
assumption is put on an endpoint cylinder). A single unmarked near-barrier
gap bounds the error for every mark. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

def interiorPath (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T : ℝ) (w : Ω) (s : ℝ) := J (interior T s) w

theorem marked_pin_factor
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {F : Set (ℝ → ℝ)} (hF : MeasurableSet F) (T d a b : ℝ) :
    let M := (interiorPath J T) ⁻¹' F
    P.real ((M ∩ finiteGrid J T d) ∩ whiteBox J T a b) =
      P.real (M ∩ finiteGrid J T d) * P.real (whiteBox J T a b) := by
  let U := {y : ℝ → ℝ | ∀ q : ℚ, y (grid T q) ≤ d * pinWall T (grid T q)}
  let W := {y : Bool → ℝ | ∀ i, y i ∈ Icc a b}
  have mu : MeasurableSet U := by
    simp only [U,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have mw : MeasurableSet W := by
    simp only [W,ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc
  have H := congrArg ENNReal.toReal ((independent_endpoints law T).measure_inter_preimage_eq_mul
    (F ∩ U) W (hF.inter mu) mw)
  rw [ENNReal.toReal_mul] at H
  exact H

theorem marked_set_gap {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {A B M : Set X} (ab : A ⊆ B) (ma : MeasurableSet A) (mm : MeasurableSet M) :
    μ.real (M ∩ B) - μ.real (M ∩ A) ≤ μ.real B - μ.real A := by
  rw [←measureReal_sdiff (inter_subset_inter_right M ab) (mm.inter ma),←measureReal_sdiff ab ma]
  apply measureReal_mono
  rintro x ⟨h,h'⟩
  exact ⟨h.2,fun hx => h' ⟨h.1,hx⟩⟩

theorem marked_pin_cost
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {F : Set (ℝ → ℝ)} (hF : MeasurableSet F) {T ε : ℝ} (hT : 0 ≤ T) (he : 0≤ε)
    (hp : 0 < P.real (whiteBox J T 0 ε)) :
    let M := (interiorPath J T) ⁻¹' F
    let B := whiteBox J T 0 ε
    let e := P.real (M ∩ finiteGrid J T 0) - P.real ((M ∩ freeGrid J T) ∩ B) / P.real B
    0 ≤ e ∧ e ≤ pinMass P J T 0 - pinMass P J T (-ε) := by
  let M := (interiorPath J T) ⁻¹' F
  let B := whiteBox J T 0 ε
  have mm : MeasurableSet M := (Measurable.of_eval (fun s => eval_meas J (interior T s))) hF
  obtain ⟨lo,hi⟩ := pin_box_event_order (J:=J) hT 0 ε
  rw [neg_zero] at hi
  have lower : P.real (M ∩ finiteGrid J T (-ε)) * P.real B ≤ P.real ((M ∩ freeGrid J T) ∩ B) := by
    rw [←marked_pin_factor law hF T (-ε) 0 ε]
    apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [lo] with w H
    intro h
    exact ⟨⟨h.1.1,(H ⟨h.1.2,h.2⟩).1⟩,h.2⟩
  have upper : P.real ((M ∩ freeGrid J T) ∩ B) ≤ P.real (M ∩ finiteGrid J T 0) * P.real B := by
    rw [←marked_pin_factor law hF T 0 0 ε]
    apply ENNReal.toReal_mono (measure_ne_top P _) (measure_mono_ae ?_)
    filter_upwards [hi] with w H
    intro h
    exact ⟨⟨h.1.1,(H ⟨h.1.2,h.2⟩).1⟩,h.2⟩
  have incl : finiteGrid J T (-ε) ⊆ finiteGrid J T 0 :=
    fun w h i => (h i).trans (mul_le_mul_of_nonneg_right (neg_nonpos.mpr he) (add_nonneg (exp_pos _).le (exp_pos _).le))
  have gap := marked_set_gap (μ:=P) incl (measurable_finiteGrid T (-ε)) mm
  exact ⟨sub_nonneg.mpr ((div_le_iff₀ hp).mpr upper),
    (sub_le_sub_left ((le_div_iff₀ hp).mpr lower) _).trans gap⟩

#print axioms marked_pin_factor
#print axioms marked_pin_cost
end KiwiLean.R007.Gaussian
