import KiwiLean.P4b.ProductGate

/-! No absolute continuity assumption is needed to pass the smooth approximation. -/
namespace KiwiLean.P4b.Gauss
open Filter MeasureTheory Real
open scoped Topology
noncomputable section

variable {ι : Type*} [Fintype ι]

theorem entire_tendsto (x : ι → ℝ) :
    Tendsto (fun n ↦ entire n x) atTop (𝓝 ((Set.Iic (0 : ι → ℝ)).indicator 1 x)) := by
  have he : (∏ i, if x i ≤ 0 then (1:ℝ) else 0) = (Set.Iic (0 : ι → ℝ)).indicator 1 x := by
    by_cases hx : x ≤ 0
    · have hp (i : ι) : x i ≤ 0 := hx i
      simp only [hp,ite_true,Finset.prod_const_one,Set.indicator_of_mem
        (show x ∈ Set.Iic 0 from hx),Pi.one_apply]
    have hn : ∃ i, ¬x i ≤ 0 := not_forall.mp hx
    obtain ⟨i,hi⟩ := hn
    rw [Set.indicator_of_notMem (show x ∉ Set.Iic 0 from hx)]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
  rw [← he]
  exact tendsto_finsetProd _ fun i _ ↦ gate_tendsto (x i)

theorem entire_limit (μ : Measure (ι → ℝ)) [IsFiniteMeasure μ] :
    Tendsto (fun n ↦ ∫ x, entire n x ∂μ) atTop (𝓝 (Orthant id μ 0)) := by
  change Tendsto _ _ (𝓝 (μ.real (Set.Iic (0 : ι → ℝ))))
  rw [← integral_indicator_one measurableSet_Iic]
  refine tendsto_integral_of_dominated_convergence (fun _ ↦ (1:ℝ))
    (fun n ↦ (entire_cont n).aestronglyMeasurable) (integrable_const _) ?_
    (Eventually.of_forall entire_tendsto)
  exact fun n ↦ Eventually.of_forall fun x ↦ by
    rw [Real.norm_eq_abs,abs_of_pos (entire_pos n x)]
    exact entire_le n x

#print axioms entire_limit
end
end KiwiLean.P4b.Gauss
