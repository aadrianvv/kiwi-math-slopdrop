import KiwiLean.R404.Dec26OrdinaryContinuityPartition
import KiwiLean.R404.Dec26OrdinaryCoupleCells
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! Weakly converging probabilities admit *exact* couplings with
arbitrarily large near-diagonal probability. This finite continuity-cell
proof uses neither a representation theorem nor measurable optimal transport. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryCouple
open TopologicalSpace Set Filter MeasureTheory Metric
open scoped ENNReal Topology Function
variable {E : Type*} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

theorem eventually_couple_above {P : ProbabilityMeasure E} {Pn : ℕ → ProbabilityMeasure E}
    (conv : Tendsto Pn atTop (𝓝 P)) {ε : ℝ} (pos : 0 < ε) {r : ℝ≥0∞} (mass : r < 1) :
    ∀ᶠ n in atTop, ∃ t : ProbabilityMeasure (E × E),
      t.toMeasure.fst = P.toMeasure ∧ t.toMeasure.snd = (Pn n).toMeasure ∧
      r < t.toMeasure {z | dist z.1 z.2 < ε} := by
  let : Nonempty E := nonempty_of_isProbabilityMeasure P.toMeasure
  obtain ⟨C,mc,disj,total,bdr,diam⟩ := continuity_partition P.toMeasure pos
  have ts : ∑' j, P.toMeasure (C j) = 1 := by rw [←measure_iUnion disj mc,total,measure_univ]
  rw [ENNReal.tsum_eq_iSup_nat] at ts
  obtain ⟨N,hn⟩ := lt_iSup_iff.mp (mass.trans_eq ts.symm)
  have lower : r < ∑ j : Fin N, P.toMeasure (C j) := by
    rwa [Fin.sum_univ_eq_sum_range (fun j => P.toMeasure (C j))]
  have lim (j : Fin N) : Tendsto (fun n => min (P.toMeasure (C j)) ((Pn n).toMeasure (C j)))
      atTop (𝓝 (P.toMeasure (C j))) := by
    simpa only [min_self] using
      (show Tendsto (fun _ : ℕ => P.toMeasure (C j)) atTop (𝓝 (P.toMeasure (C j))) from tendsto_const_nhds).min
        (ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' conv (bdr j))
  filter_upwards [(tendsto_finsetSum Finset.univ (fun j (_ : j ∈ (Finset.univ : Finset (Fin N))) =>
    lim j)).eventually_const_lt lower] with n hn
  obtain ⟨t,tl,tr,pr,price⟩ := match_cells P.toMeasure (Pn n).toMeasure
    (fun j : Fin N => C j) (fun j => mc j) (fun _ _ h => disj (Fin.val_ne_of_ne h))
    {z | dist z.1 z.2 < ε} (fun j z h => diam j _ h.1 _ h.2)
  exact ⟨⟨t,pr⟩,tl,tr,hn.trans_le price⟩

#print axioms eventually_couple_above
end KiwiLean.R404.OrdinaryCouple
end

