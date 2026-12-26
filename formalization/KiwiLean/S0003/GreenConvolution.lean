import KiwiLean.S0003.GreenNearIntegral
import KiwiLean.S0003.GreenFarIntegral
import KiwiLean.S0003.GreenMiddleIntegral

/-! Full two-center product upper estimate under a polynomial small-ball
bound at the two centers. The four regions cover all noncenter points;
no stochastic assumption enters the geometric convolution. -/
namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem greenConvolution_bound (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (hC : 0 ≤ C) (p d k l : ℕ)
    (hp : 0 < p) (hk : 0 < k) (hl : 0 < l)
    (hd : d=p+k) (hexp : 2*p=d+l)
    (gx : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d))
    (gy : ∀ r : ℝ, 0 < r → μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z, ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y)) ∂μ ≤
      (ENNReal.ofReal (((2:ℝ)/dist x y)^p) *
        ENNReal.ofReal (C*2^p*(dist x y/2)^k/(1-((1:ℝ)/2)^k))) +
      (ENNReal.ofReal (((2:ℝ)/dist x y)^p) *
        ENNReal.ofReal (C*2^p*(dist x y/2)^k/(1-((1:ℝ)/2)^k))) +
      (ENNReal.ofReal ((2:ℝ)^p) * ENNReal.ofReal (C*2^d/(2*dist x y)^l/(1-((1:ℝ)/2)^l))) +
      (ENNReal.ofReal (((2:ℝ)/dist x y)^(2*p)) * ENNReal.ofReal (C*(2*dist x y)^d)) := by
  let f : X→ℝ≥0∞ := fun z => ENNReal.ofReal (inversePower p (dist z x)*inversePower p (dist z y))
  let A : Set X := {z | 0 < dist z x ∧ 0 < dist z y}
  let B : Set X := {z | 0 < dist z x ∧ dist z x ≤ dist x y/2}
  let D : Set X := {z | 0 < dist z y ∧ dist z y ≤ dist x y/2}
  let E : Set X := {z | 2*dist x y ≤ dist z x}
  have mx : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have my : Measurable (fun z : X => dist z y) := (continuous_id.dist continuous_const).measurable
  have mA : MeasurableSet A := (measurableSet_lt measurable_const mx).inter (measurableSet_lt measurable_const my)
  have hI : A.indicator f=f := by
    funext z
    by_cases hz : z∈A
    · simp [Set.indicator_of_mem hz]
    · have h : dist z x=0 ∨ dist z y=0 := by
        by_contra hn
        have H := not_or.mp hn
        exact hz ⟨dist_nonneg.lt_of_ne' H.1,dist_nonneg.lt_of_ne' H.2⟩
      rcases h with hx|hy
      · simp [Set.indicator_of_notMem hz,f,inversePower,hx,zero_pow hp.ne']
      · simp [Set.indicator_of_notMem hz,f,inversePower,hy,zero_pow hp.ne']
  have hsub : A ⊆ ((B ∪ D) ∪ E) ∪ greenMiddle x y := by
    intro z hz
    by_cases hB : dist z x ≤ dist x y/2
    · exact Or.inl (Or.inl (Or.inl ⟨hz.1,hB⟩))
    by_cases hD : dist z y ≤ dist x y/2
    · exact Or.inl (Or.inl (Or.inr ⟨hz.2,hD⟩))
    by_cases hE : 2*dist x y ≤ dist z x
    · exact Or.inl (Or.inr hE)
    exact Or.inr ⟨(lt_of_not_ge hB).le,(lt_of_not_ge hD).le,(lt_of_not_ge hE).le⟩
  have hcover : (∫⁻ z, f z ∂μ) ≤
      (∫⁻ z in B,f z ∂μ)+(∫⁻ z in D,f z ∂μ)+(∫⁻ z in E,f z ∂μ)+(∫⁻ z in greenMiddle x y,f z ∂μ) := by
    have heq : (∫⁻ z, f z ∂μ) = ∫⁻ z in A,f z ∂μ := by rw [←lintegral_indicator mA,hI]
    rw [heq]
    apply (lintegral_mono' (Measure.restrict_mono hsub le_rfl) (show f ≤ f from le_rfl)).trans
    apply (lintegral_union_le f ((B∪D)∪E) (greenMiddle x y)).trans
    apply add_le_add _ le_rfl
    apply (lintegral_union_le f (B∪D) E).trans
    exact add_le_add (lintegral_union_le f B D) le_rfl
  have gx' : ∀ r : ℝ, 0 < r → r ≤ dist x y/2 → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^(p+k)) := by
    intro r hr _;rw [←hd];exact gx r hr
  have gy' : ∀ r : ℝ, 0 < r → r ≤ dist y x/2 → μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C*r^(p+k)) := by
    intro r hr _;rw [←hd];exact gy r hr
  have hB := greenNearIntegral μ x y C hxy hC p k hk gx'
  have hD := greenNearIntegral μ y x C (by simpa [dist_comm] using hxy) hC p k hk gy'
  rw [dist_comm y x] at hD
  simp only [mul_comm (inversePower p (dist _ y)) (inversePower p (dist _ x))] at hD
  have hE := greenFarIntegral μ x y C hxy hC p d l hl hexp gx
  have hM := greenMiddleIntegral μ x y C hxy p d (gx _ (by positivity))
  exact hcover.trans (add_le_add (add_le_add (add_le_add hB hD) hE) hM)

#print axioms greenConvolution_bound
end
end KiwiLean.S0003
