import KiwiLean.S0012.PopulationLimit

/-! Literal convergence and true descendant smoothing from summable
absolute innovations on the normalized finite-generation population. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology Classical BigOperators
noncomputable section

theorem limit_of_summable {m : ℝ} {T : Tree} (h : Summable (fun n => increment m n T)) :
    Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T)) := by
  have he (n : ℕ) : (1:ℝ)+(∑ i∈Finset.range n,increment m i T)=population m n T := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.sum_range_succ,←add_assoc,ih]
      unfold increment; ring
  have ht := (tendsto_const_nhds (x:=(1:ℝ))).add h.hasSum.tendsto_sum_nat
  simpa only [he,popLimit] using ht

#print axioms limit_of_summable

end
end KiwiLean.S0012
