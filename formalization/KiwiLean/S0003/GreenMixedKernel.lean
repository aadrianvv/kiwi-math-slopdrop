import KiwiLean.S0003.GreenNearIntegral
import KiwiLean.S0003.GreenMiddleIntegral
import KiwiLean.S0003.GreenFarIntegral
import KiwiLean.S0003.GreenCriticalShells

namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

omit [MeasurableSpace X] [BorelSpace X] in
theorem mixed_near_other_kernel (p q : ℕ) (x y z : X) (hxy : 0 < dist x y)
    (hz : dist z x ≤ dist x y/2) :
    inversePower p (dist z x)*inversePower q (dist z y) ≤
      inversePower p (dist z x)*((2:ℝ)/dist x y)^q := by
  have ht := dist_triangle x z y
  rw [dist_comm x z] at ht
  have hother : dist x y/2 ≤ dist z y := by linarith
  have H := inversePower_antitone q (by positivity : 0 < dist x y/2) hother
  have E : inversePower q (dist x y/2) = ((2:ℝ)/dist x y)^q := by
    unfold inversePower
    rw [←one_div_pow]
    congr 1
    field_simp
  rw [E] at H
  exact mul_le_mul_of_nonneg_left H (by unfold inversePower; positivity)

omit [MeasurableSpace X] [BorelSpace X] in
theorem mixed_away_two_kernel (p q : ℕ) (x y z : X) (hxy : 0 < dist x y)
    (hx : dist x y/2 ≤ dist z x) (hy : dist x y/2 ≤ dist z y) :
    inversePower p (dist z x)*inversePower q (dist z y) ≤ ((2:ℝ)/dist x y)^(p+q) := by
  have E (k : ℕ) : inversePower k (dist x y/2) = ((2:ℝ)/dist x y)^k := by
    unfold inversePower
    rw [←one_div_pow]
    congr 1
    field_simp
  have hx' := inversePower_antitone p (by positivity : 0 < dist x y/2) hx
  have hy' := inversePower_antitone q (by positivity : 0 < dist x y/2) hy
  rw [E p] at hx'
  rw [E q] at hy'
  rw [pow_add]
  exact mul_le_mul hx' hy' (by unfold inversePower; positivity) (by positivity)

omit [MeasurableSpace X] [BorelSpace X] in
theorem mixed_far_other_kernel (p q : ℕ) (x y z : X) (hxy : 0 < dist x y)
    (hz : 2*dist x y ≤ dist z x) :
    inversePower p (dist z x)*inversePower q (dist z y) ≤ (2:ℝ)^q*inversePower (p+q) (dist z x) := by
  have ht := dist_triangle z y x
  rw [dist_comm y x] at ht
  have hother : dist z x/2 ≤ dist z y := by linarith
  have hx : 0 < dist z x := by linarith
  have H := mul_le_mul_of_nonneg_left (inversePower_antitone q (by positivity : 0 < dist z x/2) hother)
    (by unfold inversePower; positivity : 0 ≤ inversePower p (dist z x))
  refine H.trans_eq ?_
  unfold inversePower
  rw [pow_add,div_pow]
  field_simp [hx.ne']

theorem mixedNearIntegral (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (hC : 0 ≤ C) (p q k : ℕ) (hk : 0 < k)
    (growth : ∀ r : ℝ, 0 < r → r ≤ dist x y/2 →
      μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^(p+k))) :
    ∫⁻ z in {z | 0 < dist z x ∧ dist z x ≤ dist x y/2},
      ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y)) ∂μ ≤
      ENNReal.ofReal (((2:ℝ)/dist x y)^q) *
        ENNReal.ofReal (C*2^p*(dist x y/2)^k/(1-((1:ℝ)/2)^k)) := by
  let A : Set X := {z | 0 < dist z x ∧ dist z x ≤ dist x y/2}
  let q₀ : ℝ≥0∞ := ENNReal.ofReal (((2:ℝ)/dist x y)^q)
  let f : X → ℝ≥0∞ := fun z => ENNReal.ofReal (inversePower p (dist z x))
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have hA : MeasurableSet A := (measurableSet_lt measurable_const hd).inter
    (measurableSet_le hd measurable_const)
  have hnear : (∫⁻ z in A, ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y)) ∂μ) ≤
      ∫⁻ z in A, q₀ * f z ∂μ := by
    apply setLIntegral_mono' hA
    intro z hz
    calc
      _ ≤ ENNReal.ofReal (inversePower p (dist z x)*((2:ℝ)/dist x y)^q) :=
        ENNReal.ofReal_le_ofReal (mixed_near_other_kernel p q x y z hxy hz.2)
      _ = q₀*f z := by
        rw [ENNReal.ofReal_mul (by unfold inversePower; positivity)]
        exact mul_comm _ _
  apply hnear.trans
  have hq : q₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' q₀ f hq]
  exact mul_le_mul_right (localKernelIntegral_explicit μ x (dist x y/2) C
    (by positivity) hC p k hk growth) _

theorem mixedMiddleIntegral (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (p q d : ℕ)
    (growth : μ (Metric.closedBall x (2*dist x y)) ≤ ENNReal.ofReal (C*(2*dist x y)^d)) :
    ∫⁻ z in greenMiddle x y,
      ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y)) ∂μ ≤
      ENNReal.ofReal (((2:ℝ)/dist x y)^(p+q)) * ENNReal.ofReal (C*(2*dist x y)^d) := by
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have he : Measurable (fun z : X => dist z y) := (continuous_id.dist continuous_const).measurable
  have hM : MeasurableSet (greenMiddle x y) :=
    (measurableSet_le measurable_const hd).inter ((measurableSet_le measurable_const he).inter
      (measurableSet_le hd measurable_const))
  have houter : μ (greenMiddle x y) ≤ ENNReal.ofReal (C*(2*dist x y)^d) :=
    (measure_mono (show greenMiddle x y ⊆ Metric.closedBall x (2*dist x y) from fun _ hz => hz.2.2)).trans growth
  have hI : (∫⁻ z in greenMiddle x y,
      ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y)) ∂μ) ≤
      ∫⁻ _ in greenMiddle x y, ENNReal.ofReal (((2:ℝ)/dist x y)^(p+q)) ∂μ := by
    apply setLIntegral_mono' hM
    intro z hz
    exact ENNReal.ofReal_le_ofReal (mixed_away_two_kernel p q x y z hxy hz.1 hz.2.1)
  apply hI.trans
  rw [setLIntegral_const]
  exact mul_le_mul_right houter _

theorem mixedFarIntegral (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (hC : 0 ≤ C) (p q d k : ℕ) (hk : 0 < k)
    (hexp : p+q=d+k)
    (growth : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in {z | 2*dist x y ≤ dist z x},
      ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y)) ∂μ ≤
      ENNReal.ofReal ((2:ℝ)^q) *
        ENNReal.ofReal (C*2^d/(2*dist x y)^k/(1-((1:ℝ)/2)^k)) := by
  let A : Set X := {z | 2*dist x y ≤ dist z x}
  let q₀ : ℝ≥0∞ := ENNReal.ofReal ((2:ℝ)^q)
  let f : X → ℝ≥0∞ := fun z => ENNReal.ofReal (inversePower (p+q) (dist z x))
  have hd : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have hA : MeasurableSet A := measurableSet_le measurable_const hd
  have hfar : (∫⁻ z in A, ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y)) ∂μ) ≤
      ∫⁻ z in A, q₀ * f z ∂μ := by
    apply setLIntegral_mono' hA
    intro z hz
    calc
      _ ≤ ENNReal.ofReal ((2:ℝ)^q*inversePower (p+q) (dist z x)) :=
        ENNReal.ofReal_le_ofReal (mixed_far_other_kernel p q x y z hxy hz)
      _ = q₀*f z := by rw [ENNReal.ofReal_mul (by positivity : 0 ≤ (2:ℝ)^q)]
  apply hfar.trans
  have hq : q₀ ≠ ⊤ := ENNReal.ofReal_ne_top
  rw [lintegral_const_mul' q₀ f hq]
  have h := exteriorKernelIntegral_explicit μ x (2*dist x y) C (by positivity) hC d k hk growth
  exact mul_le_mul_right (show (∫⁻ z in A, f z ∂μ) ≤ _ by simpa [f,inversePower,hexp,A] using h) _


#print axioms mixedNearIntegral
#print axioms mixedMiddleIntegral
#print axioms mixedFarIntegral
end
end KiwiLean.S0003
