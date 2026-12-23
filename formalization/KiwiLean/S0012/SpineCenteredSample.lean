import KiwiLean.S0012.SpineProbabilistic

namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section

variable {Ω ι : Type*} [MeasurableSpace Ω] [DecidableEq ι]

theorem centered_quotient_sample (P : Measure Ω) [IsProbabilityMeasure P] (I : Finset ι)
    (W G : ι→Ω→ℝ) (hW : ∀ i, Measurable (W i)) (hG : ∀ i, Measurable (G i))
    (hWp : ∀ᵐ ω ∂P,∀ i∈I,0≤W i ω)
    (hpos : ∀ᵐ ω ∂P,0<∑ i∈I,W i ω)
    (Y : ι→Ω→ℝ) (hY : ∀ i ω,Y i ω=W i ω*G i ω)
    (hLp : ∀ i∈I,MemLp (Y i) 2 P) (hInd : iIndepFun Y P)
    (hmean : ∀ i∈I,∫ ω,Y i ω ∂P=0)
    (a : ℝ) (ha : 0<a)
    (V B E : ℝ≥0∞)
    (hVar : ∀ i∈I,∫⁻ ω,ENNReal.ofReal ((Y i ω)^2) ∂P≤V)
    (hWeight : ∀ i∈I,∫⁻ ω,ENNReal.ofReal (W i ω*(G i ω)^2) ∂P≤B)
    (hSide : ∀ i∈I,IndepFun (fun ω=>ENNReal.ofReal (W i ω*(G i ω)^2))
      (fun ω=>∑ j∈I.erase i,W j ω) P)
    (hBad : ∀ i∈I,P {ω | ∑ j∈I.erase i,W j ω<a}≤E) :
    ∫⁻ ω,ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/(∑ i∈I,W i ω)) ∂P ≤
      ENNReal.ofReal a⁻¹*((I.card:ℝ≥0∞)*V)+(I.card:ℝ≥0∞)*(B*E) := by
  have H := expected_weighted_ratio_truncate P I W G hW hG a ha hWp hpos
  have hnum : (∫⁻ ω,ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/a) ∂P) ≤
      ENNReal.ofReal a⁻¹*((I.card:ℝ≥0∞)*V) := by
    have eq (ω : Ω) : ENNReal.ofReal ((∑ i∈I,W i ω*G i ω)^2/a)=
      ENNReal.ofReal a⁻¹ * ENNReal.ofReal ((∑ i∈I,Y i ω)^2) := by
      rw [ENNReal.ofReal_div_of_pos ha,div_eq_mul_inv,ENNReal.ofReal_inv_of_pos ha,mul_comm]
      congr 2
      exact congrArg (fun x : ℝ=>x^2) (Finset.sum_congr rfl fun i _=>(hY i ω).symm)
    simp_rw [eq]
    have hYm (i : ι) : Measurable (Y i) := by
      rw [show Y i=fun ω=>W i ω*G i ω from funext (hY i)]
      exact (hW i).mul (hG i)
    have hS : Measurable (fun ω=>ENNReal.ofReal ((∑ i∈I,Y i ω)^2)) :=
      ((Finset.measurable_sum _ fun i _=>hYm i).pow_const 2).ennreal_ofReal
    rw [lintegral_const_mul _ hS,centered_second_moment P I Y hLp hInd hmean]
    apply mul_le_mul_right
    exact (Finset.sum_le_sum hVar).trans_eq (by simp)
  have hden : (∑ i∈I,∫⁻ ω,(if (∑ j∈I.erase i,W j ω)<a then ENNReal.ofReal (W i ω*(G i ω)^2) else 0) ∂P) ≤
      (I.card:ℝ≥0∞)*(B*E) := by
    calc
      _ ≤ ∑ _i∈I,B*E := by
        apply Finset.sum_le_sum
        intro i hi
        rw [independent_bad_term P (fun ω=>ENNReal.ofReal (W i ω*(G i ω)^2)) (fun ω=>∑ j∈I.erase i,W j ω) ((hW i).mul ((hG i).pow_const 2)).ennreal_ofReal
           (Finset.measurable_sum _ fun j _=>hW j) (hSide i hi) a]
        exact mul_le_mul' (hWeight i hi) (hBad i hi)
      _ = _ := by simp
  exact H.trans (add_le_add hnum hden)

#print axioms centered_quotient_sample
end
end KiwiLean.S0012
