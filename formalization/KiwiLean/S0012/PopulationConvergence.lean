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

/-- Convergence at every possible descendant at once yields the additive
smoothing law of the *actual* population limit. -/
theorem popLimit_smoothing (ν : Measure ℕ) [IsProbabilityMeasure ν] (m : ℝ)
    (hc : ∀ᵐ T ∂gw ν, Tendsto (fun n => population m n T) atTop (𝓝 (popLimit m T))) :
    ∀ᵐ T ∂gw ν, popLimit m T = (∑ i ∈ Finset.range (T []), popLimit m (below T [i])) / m := by
  have allsub : ∀ᵐ T ∂gw ν, ∀ v, Tendsto (fun n => population m n (below T v)) atTop (𝓝 (popLimit m (below T v))) := by
    apply ae_all_iff.mpr; intro v
    exact (below_preserving ν v).quasiMeasurePreserving.tendsto_ae hc
  filter_upwards [hc,allsub] with T ht hs
  have hsum := tendsto_finset_sum (Finset.range (T [])) (fun i _ => hs [i])
  have he := ht.comp (tendsto_add_atTop_nat 1)
  apply tendsto_nhds_unique he
  simpa only [Function.comp_apply,population_succ] using hsum.div_const m

#print axioms popLimit_smoothing
end
end KiwiLean.S0012
