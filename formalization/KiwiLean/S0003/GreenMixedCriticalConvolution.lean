import KiwiLean.S0003.GreenMixedFarCriticalIntegral
import KiwiLean.S0003.GreenConvolution

namespace KiwiLean.S0003
open MeasureTheory Set
open scoped ENNReal
noncomputable section
variable {X : Type*} [MetricSpace X] [MeasurableSpace X] [BorelSpace X]

theorem mixedConvolution_critical (μ : Measure X) (x y : X) (C : ℝ)
    (hxy : 0 < dist x y) (hC : 0 ≤ C) (p q d kx ky J : ℕ)
    (hp : 0 < p) (hq : 0 < q) (hkx : 0 < kx) (hky : 0 < ky) 
    (hdx : d=p+kx) (hdy : d=q+ky) (hexp : p+q=d)
    (gx : ∀ r : ℝ, 0 < r → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^d))
    (gy : ∀ r : ℝ, 0 < r → μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C*r^d)) :
    ∫⁻ z in Metric.closedBall x (2*dist x y*(2:ℝ)^(J+1)), ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y)) ∂μ ≤
      (ENNReal.ofReal (((2:ℝ)/dist x y)^q) *
        ENNReal.ofReal (C*2^p*(dist x y/2)^kx/(1-((1:ℝ)/2)^kx))) +
      (ENNReal.ofReal (((2:ℝ)/dist x y)^p) *
        ENNReal.ofReal (C*2^q*(dist x y/2)^ky/(1-((1:ℝ)/2)^ky))) +
      (ENNReal.ofReal ((2:ℝ)^q) * ((J+1:ℝ≥0∞)*ENNReal.ofReal (C*2^d))) +
      (ENNReal.ofReal (((2:ℝ)/dist x y)^(p+q)) * ENNReal.ofReal (C*(2*dist x y)^d)) := by
  let f : X→ℝ≥0∞ := fun z => ENNReal.ofReal (inversePower p (dist z x)*inversePower q (dist z y))
  let U := Metric.closedBall x (2*dist x y*(2:ℝ)^(J+1))
  let A : Set X := {z | 0 < dist z x ∧ 0 < dist z y} ∩ U
  let B : Set X := {z | 0 < dist z x ∧ dist z x ≤ dist x y/2}
  let D : Set X := {z | 0 < dist z y ∧ dist z y ≤ dist x y/2}
  let E : Set X := boundedExterior x (2*dist x y) J
  have mx : Measurable (fun z : X => dist z x) := (continuous_id.dist continuous_const).measurable
  have my : Measurable (fun z : X => dist z y) := (continuous_id.dist continuous_const).measurable
  have mA : MeasurableSet A := ((measurableSet_lt measurable_const mx).inter (measurableSet_lt measurable_const my)).inter Metric.isClosed_closedBall.measurableSet
  have hI : A.indicator f=U.indicator f := by
    funext z
    by_cases hzU : z∈U
    · by_cases hz : z∈A
      · simp [Set.indicator_of_mem hz,Set.indicator_of_mem hzU]
      · have h : dist z x=0 ∨ dist z y=0 := by
          by_contra hn
          have H := not_or.mp hn
          exact hz ⟨⟨dist_nonneg.lt_of_ne' H.1,dist_nonneg.lt_of_ne' H.2⟩,hzU⟩
        rcases h with hx|hy
        · simp [Set.indicator_of_notMem hz,Set.indicator_of_mem hzU,f,inversePower,hx,zero_pow hp.ne']
        · simp [Set.indicator_of_notMem hz,Set.indicator_of_mem hzU,f,inversePower,hy,zero_pow hq.ne']
    · have hn : z∉A := fun h => hzU h.2
      simp [Set.indicator_of_notMem hn,Set.indicator_of_notMem hzU]
  have hsub : A ⊆ ((B ∪ D) ∪ E) ∪ greenMiddle x y := by
    intro z hz
    by_cases hB : dist z x ≤ dist x y/2
    · exact Or.inl (Or.inl (Or.inl ⟨hz.1.1,hB⟩))
    by_cases hD : dist z y ≤ dist x y/2
    · exact Or.inl (Or.inl (Or.inr ⟨hz.1.2,hD⟩))
    by_cases hE : 2*dist x y ≤ dist z x
    · exact Or.inl (Or.inr ⟨hE, by simpa [U,Metric.mem_closedBall] using hz.2⟩)
    exact Or.inr ⟨(lt_of_not_ge hB).le,(lt_of_not_ge hD).le,(lt_of_not_ge hE).le⟩
  have hcover : (∫⁻ z in U, f z ∂μ) ≤
      (∫⁻ z in B,f z ∂μ)+(∫⁻ z in D,f z ∂μ)+(∫⁻ z in E,f z ∂μ)+(∫⁻ z in greenMiddle x y,f z ∂μ) := by
    have heq : (∫⁻ z in U, f z ∂μ) = ∫⁻ z in A,f z ∂μ := by rw [←lintegral_indicator mA,hI,lintegral_indicator Metric.isClosed_closedBall.measurableSet]
    rw [heq]
    apply (lintegral_mono' (Measure.restrict_mono hsub le_rfl) (show f ≤ f from le_rfl)).trans
    apply (lintegral_union_le f ((B∪D)∪E) (greenMiddle x y)).trans
    apply add_le_add _ le_rfl
    apply (lintegral_union_le f (B∪D) E).trans
    exact add_le_add (lintegral_union_le f B D) le_rfl
  have gx' : ∀ r : ℝ, 0 < r → r ≤ dist x y/2 → μ (Metric.closedBall x r) ≤ ENNReal.ofReal (C*r^(p+kx)) := by
    intro r hr _;rw [←hdx];exact gx r hr
  have gy' : ∀ r : ℝ, 0 < r → r ≤ dist y x/2 → μ (Metric.closedBall y r) ≤ ENNReal.ofReal (C*r^(q+ky)) := by
    intro r hr _;rw [←hdy];exact gy r hr
  have hB := mixedNearIntegral μ x y C hxy hC p q kx hkx gx'
  have hD := mixedNearIntegral μ y x C (by simpa [dist_comm] using hxy) hC q p ky hky gy'
  rw [dist_comm y x] at hD
  simp only [mul_comm (inversePower q (dist _ y)) (inversePower p (dist _ x))] at hD
  have hE := mixedFarCriticalIntegral μ x y C hxy p q d J hexp gx
  have hM := mixedMiddleIntegral μ x y C hxy p q d (gx _ (by positivity))
  exact hcover.trans (add_le_add (add_le_add (add_le_add hB hD) hE) hM)


#print axioms mixedConvolution_critical
end
end KiwiLean.S0003
