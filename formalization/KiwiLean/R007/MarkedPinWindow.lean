import KiwiLean.R007.MarkSetGap
import KiwiLean.R007.ActualPinAmplitudes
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
open scoped ENNReal Topology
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

/-- On the genuine survival scale a shrinking positive pin box has vanishing
absolute effect, even when both the box width AND the bounded endpoint mark
vary arbitrarily with the growing horizon. The scale is not free: it has a
strictly positive limit for the original unpadded hard window. -/
theorem moving_marked_pin_cost
    (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P) :
    ∃ θ C : ℝ, 0≤θ ∧ 0<C ∧
      Tendsto (fun t => exp (θ*t)*pinMass P J t 0) atTop (𝓝 C) ∧
      ∀ e : ℝ → ℝ, Tendsto e atTop (𝓝 0) → (∀ᶠ t in atTop,0<e t) →
      ∀ F : ℝ → Set (ℝ → ℝ), (∀ t, MeasurableSet (F t)) →
      Tendsto (fun t =>
        let M := (interiorPath J t) ⁻¹' F t
        let B := whiteBox J t 0 (e t)
        exp (θ*t)*(P.real (M ∩ finiteGrid J t 0)-P.real ((M ∩ freeGrid J t) ∩ B)/P.real B))
        atTop (𝓝 0) := by
  obtain ⟨θ,C,htheta,pos,_,_,_,limits⟩ := actual_pin_amplitudes law
  have H := limits (D:=fun _ => (0:ℝ)) tendsto_const_nhds
  refine ⟨θ,C 0,htheta,pos 0,H,?_⟩
  intro e he hm F mF
  have hn : Tendsto (fun t => -(e t)) atTop (𝓝 0) := by simpa only [neg_zero] using he.neg
  have gap : Tendsto (fun t => exp (θ*t)*(pinMass P J t 0-pinMass P J t (-(e t)))) atTop (𝓝 0) := by
    simpa only [mul_sub,sub_self] using H.sub (limits hn)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds gap
  · filter_upwards [eventually_ge_atTop (0:ℝ),hm] with t ht et
    have pb : 0 < P.real (whiteBox J t 0 (e t)) := (white_box_mass law ht 0 (e t)).symm ▸ independentPinMass_pos et
    exact mul_nonneg (exp_pos _).le (marked_pin_cost law (mF t) ht et.le pb).1
  · filter_upwards [eventually_ge_atTop (0:ℝ),hm] with t ht et
    have pb : 0 < P.real (whiteBox J t 0 (e t)) := (white_box_mass law ht 0 (e t)).symm ▸ independentPinMass_pos et
    exact mul_le_mul_of_nonneg_left (marked_pin_cost law (mF t) ht et.le pb).2 (exp_pos _).le
#print axioms moving_marked_pin_cost
#print axioms marked_pin_factor
#print axioms marked_pin_cost
end KiwiLean.R007.Gaussian
