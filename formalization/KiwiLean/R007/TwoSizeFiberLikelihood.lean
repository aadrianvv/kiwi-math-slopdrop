import KiwiLean.R007.FiberLikelihood

/-! Two genuine independent terminal size reserves reweight any common
outside event by the product of their atom probabilities. The remaining
outside data, including all paths and marks, need not be independent.
The conditional limits are obtained without a bivariate local limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology

theorem two_size_fiber_weight {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    (ν η:Measure ℕ) [IsFiniteMeasure ν] [IsFiniteMeasure η]
    (T U:Ω→ℕ) (hT:Measurable T) (hU:Measurable U)
    (B:Set Ω) (hB:MeasurableSet B) (n m:ℕ) :
    (μ.prod (ν.prod η)).real {z:Ω×(ℕ×ℕ) | z.1∈B ∧
        T z.1+z.2.1=n ∧ U z.1+z.2.2=m} =
      ∫ x in B,residualMass ν n (T x)*residualMass η m (U x) ∂μ := by
  let D (t:ℕ):ℝ≥0∞ := if t≤n then ν {n-t} else 0
  let F (t:ℕ):ℝ≥0∞ := if t≤m then η {m-t} else 0
  let E := {z:Ω×(ℕ×ℕ) | z.1∈B ∧ T z.1+z.2.1=n ∧ U z.1+z.2.2=m}
  have me : MeasurableSet E := (hB.preimage measurable_fst).inter
    (((measurableSet_singleton n).preimage
      ((hT.comp measurable_fst).add (measurable_fst.comp measurable_snd))).inter
      ((measurableSet_singleton m).preimage
      ((hU.comp measurable_fst).add (measurable_snd.comp measurable_snd))))
  have L : (μ.prod (ν.prod η)) E = ∫⁻x in B,D (T x)*F (U x) ∂μ := by
    rw [Measure.prod_apply me,←lintegral_indicator hB]
    apply lintegral_congr_ae; apply ae_of_all;intro x
    change (ν.prod η) ((Prod.mk x)⁻¹' E) = B.indicator (fun x=>D (T x)*F (U x)) x
    by_cases h : x∈B
    · rw [indicator_of_mem h];dsimp only [D,F]
      by_cases ht:T x≤n <;> by_cases hu:U x≤m
      · rw [ite_eq_left ht,ite_eq_left hu,←Measure.prod_prod]
        congr 1;ext y;change (x∈B ∧ T x+y.1=n ∧ U x+y.2=m) ↔ _
        simp only [h,true_and,Set.mem_prod,Set.mem_singleton_iff]
        omega
      · rw [ite_eq_left ht,ite_eq_right hu,mul_zero]
        have hj : (Prod.mk x)⁻¹' E=∅ := by
          ext y;change (x∈B ∧ T x+y.1=n ∧ U x+y.2=m) ↔ False;simp only [h,true_and,iff_false];omega
        rw [hj,measure_empty]
      · rw [ite_eq_right ht,ite_eq_left hu,zero_mul]
        have hj : (Prod.mk x)⁻¹' E=∅ := by
          ext y;change (x∈B ∧ T x+y.1=n ∧ U x+y.2=m) ↔ False;simp only [h,true_and,iff_false];omega
        rw [hj,measure_empty]
      · rw [ite_eq_right ht,ite_eq_right hu,zero_mul]
        have hj : (Prod.mk x)⁻¹' E=∅ := by
          ext y;change (x∈B ∧ T x+y.1=n ∧ U x+y.2=m) ↔ False;simp only [h,true_and,iff_false];omega
        rw [hj,measure_empty]
    · rw [indicator_of_notMem h]
      have hj : (Prod.mk x)⁻¹' E=∅ := by
        ext y;change (x∈B ∧ T x+y.1=n ∧ U x+y.2=m) ↔ False;tauto
      rw [hj,measure_empty]
  change ((μ.prod (ν.prod η)) E).toReal=_
  rw [L,←integral_toReal (μ:=μ.restrict B) (f:=fun x=>D (T x)*F (U x))
    (((measurable_of_countable D).comp hT).mul ((measurable_of_countable F).comp hU)).aemeasurable]
  · apply integral_congr_ae;apply ae_of_all;intro x
    by_cases ht:T x≤n <;> by_cases hu:U x≤m <;>
      simp [D,F,residualMass,ht,hu,measureReal_def,ENNReal.toReal_mul]
  · apply ae_of_all;intro x;dsimp [D,F];split_ifs <;> try simp
    exact lt_top_iff_ne_top.mpr (ENNReal.mul_ne_top (measure_ne_top ν _) (measure_ne_top η _))

theorem two_size_fiber_convergence {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω)
    [IsFiniteMeasure μ] (ν η:ℕ→Measure ℕ)
    [∀j,IsProbabilityMeasure (ν j)] [∀j,IsProbabilityMeasure (η j)]
    (T U:ℕ→Ω→ℕ) (hT:∀j,Measurable (T j)) (hU:∀j,Measurable (U j))
    (n m:ℕ→ℕ) (s t:ℕ→ℝ) (W V:Ω→ℝ) (C D:ℝ)
    (B:Set Ω) (hB:MeasurableSet B)
    (hcap:∀j x, ‖s j*residualMass (ν j) (n j) (T j x)‖≤C)
    (kcap:∀j x, ‖t j*residualMass (η j) (m j) (U j x)‖≤D)
    (hconv:∀ᵐ x ∂μ, Tendsto (fun j=>s j*residualMass (ν j) (n j) (T j x)) atTop (𝓝 (W x)))
    (kconv:∀ᵐ x ∂μ, Tendsto (fun j=>t j*residualMass (η j) (m j) (U j x)) atTop (𝓝 (V x))) :
    Tendsto (fun j=>s j*t j*(μ.prod ((ν j).prod (η j))).real
      {z:Ω×(ℕ×ℕ) | z.1∈B ∧ T j z.1+z.2.1=n j ∧ U j z.1+z.2.2=m j})
      atTop (𝓝 (∫ x in B,W x*V x ∂μ)) := by
  let f := fun j x=>s j*residualMass (ν j) (n j) (T j x)
  let g := fun j x=>t j*residualMass (η j) (m j) (U j x)
  have fme j : Measurable (f j) :=
    measurable_const.mul ((measurable_of_countable (residualMass (ν j) (n j))).comp (hT j))
  have gme j : Measurable (g j) :=
    measurable_const.mul ((measurable_of_countable (residualMass (η j) (m j))).comp (hU j))
  have hlim : ∀ᵐ x ∂μ, Tendsto (fun j=>f j x*g j x) atTop (𝓝 (W x*V x)) := by
    filter_upwards [hconv,kconv] with x hx hy
    exact hx.mul hy
  have H := tendsto_integral_of_dominated_convergence (μ:=μ.restrict B) (fun _=>max 0 C*max 0 D)
    (fun j=>((fme j).mul (gme j)).aestronglyMeasurable)
    (integrable_const _) (fun j=>ae_of_all _ (fun x=>by
      change ‖f j x*g j x‖≤max 0 C*max 0 D
      rw [norm_mul]
      exact mul_le_mul ((hcap j x).trans (le_max_right _ _)) ((kcap j x).trans (le_max_right _ _))
        (norm_nonneg _) (le_max_left _ _))) (ae_restrict_of_ae hlim)
  refine H.congr' (Eventually.of_forall fun j=>?_)
  change (∫ x in B,f j x*g j x ∂μ) = s j*t j*(μ.prod ((ν j).prod (η j))).real
      {z:Ω×(ℕ×ℕ) | z.1∈B ∧ T j z.1+z.2.1=n j ∧ U j z.1+z.2.2=m j}
  rw [two_size_fiber_weight μ (ν j) (η j) (T j) (U j) (hT j) (hU j) B hB (n j) (m j),←integral_const_mul]
  apply integral_congr_ae
  apply ae_of_all;intro x
  dsimp only [f,g];ring

#print axioms two_size_fiber_weight
#print axioms two_size_fiber_convergence
end KiwiLean.R007.BlockFourier
