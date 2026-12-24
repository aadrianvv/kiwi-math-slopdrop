import KiwiLean.R007.PinStability
/-! An actual pin box in the two independent exterior noises squeezes the
finite-interval reference probability without ever evaluating a conditional
density on a single pin. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a KiwiLean.P4a.Isonormal
open scoped ENNReal
variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}
def whiteBox (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T a b : ℝ) : Set Ω :=
  {w | ∀ i : Bool, J (exterior T i) w ∈ Icc a b}
def freeGrid (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T : ℝ) : Set Ω :=
  {w | ∀ i : ℚ, J (load (grid T i)) w ≤ 0}
def finiteGrid (J : Gaussian.Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)) (T d : ℝ) : Set Ω :=
  {w | ∀ i : ℚ, J (interior T (grid T i)) w ≤ d*pinWall T (grid T i)}

theorem pin_factor (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (T d a b : ℝ) : P.real (finiteGrid J T d ∩ whiteBox J T a b) =
      pinMass P J T d * P.real (whiteBox J T a b) := by
  let U := {y : ℝ → ℝ | ∀ i : ℚ, y (grid T i) ≤ d*pinWall T (grid T i)}
  let W := {y : Bool → ℝ | ∀ i : Bool, y i ∈ Icc a b}
  have Um : MeasurableSet U := by
    simp only [U,ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le (measurable_pi_apply _) measurable_const
  have Wm : MeasurableSet W := by
    simp only [W,ofPred_forall]
    exact MeasurableSet.iInter fun i => (measurable_pi_apply i) measurableSet_Icc
  have H := congrArg ENNReal.toReal ((independent_endpoints law T).measure_inter_preimage_eq_mul U W Um Wm)
  rw [ENNReal.toReal_mul] at H
  exact H

private theorem box_upper {x y z α β b : ℝ} (A : y ≤ b) (B : z ≤ b) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (H : x ≤ -b*(α+β)) : x+α*y+β*z ≤ 0 := by
  nlinarith only [H,mul_le_mul_of_nonneg_left A ha,mul_le_mul_of_nonneg_left B hb]
private theorem box_lower {x y z α β a : ℝ} (A : a ≤ y) (B : a ≤ z) (ha : 0 ≤ α) (hb : 0 ≤ β)
    (H : x+α*y+β*z ≤ 0) : x ≤ -a*(α+β) := by
  nlinarith only [H,mul_le_mul_of_nonneg_left A ha,mul_le_mul_of_nonneg_left B hb]

theorem pin_box_sandwich (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {T : ℝ} (hT : 0 ≤ T) (a b : ℝ) :
    pinMass P J T (-b) * P.real (whiteBox J T a b) ≤ P.real (freeGrid J T ∩ whiteBox J T a b) ∧
    P.real (freeGrid J T ∩ whiteBox J T a b) ≤ pinMass P J T (-a) * P.real (whiteBox J T a b) := by
  rw [← pin_factor law T (-b) a b,← pin_factor law T (-a) a b]
  have S := split_countable J (T:=T) (grid T) (grid_mem hT)
  constructor
  · apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [S] with w eq
    rintro ⟨hw,box⟩
    refine ⟨fun i => ?_,box⟩
    change J (load (grid T i)) w ≤ 0
    rw [eq i]
    have A : J beginNoise w ≤ b := (box false).2
    have B : J (endNoise T) w ≤ b := (box true).2
    have H := hw i
    change _ ≤ -b*(exp (-(grid T i)/2)+exp (-(T-grid T i)/2)) at H
    exact box_upper A B (exp_pos _).le (exp_pos _).le H
  · apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [S] with w eq
    rintro ⟨hw,box⟩
    refine ⟨fun i => ?_,box⟩
    have A : a ≤ J beginNoise w := (box false).1
    have B : a ≤ J (endNoise T) w := (box true).1
    have H := hw i
    change J (load (grid T i)) w ≤ 0 at H
    rw [eq i] at H
    change _ ≤ -a*(exp (-(grid T i)/2)+exp (-(T-grid T i)/2))
    exact box_lower A B (exp_pos _).le (exp_pos _).le H

#print axioms pin_factor
#print axioms pin_box_sandwich
end KiwiLean.R007.Gaussian
