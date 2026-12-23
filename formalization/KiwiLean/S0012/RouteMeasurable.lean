import KiwiLean.S0012.RoutePolicy
import Mathlib.Probability.ProbabilityMassFunction.Constructions

/-! Measurability and literal finite child laws for the noisy intrinsic rule. -/
namespace KiwiLean.S0012.Schedule
open Set MeasureTheory
open scoped ENNReal Classical
noncomputable section

variable (s : Schedule)

theorem measurable_candidates (n : ℕ) : Measurable (s.candidates n) := by
  apply measurable_finset_iff.mpr; intro i
  apply measurableSet_setOfPred.mp
  simpa only [candidates,Finset.mem_filter,Finset.mem_range,Set.ofPred_and] using
    (measurableSet_lt measurable_const (measurable_pi_apply ([]:Address))).inter (s.measurableSet_childTest n i)

theorem measurable_stage (n : ℕ) : Measurable (s.stage n) :=
  measurable_const.ite (measurableSet_eq_fun (measurable_pi_apply []) measurable_const) measurable_const

theorem measurable_splitAt (k i : ℕ) : Measurable (fun T => s.splitAt k T i) := by
  have hm : Measurable (fun T : Tree => Finset.range (T [])) :=
    (measurable_of_countable Finset.range).comp (measurable_pi_apply [])
  cases k with
  | zero => exact (measurable_of_countable (fun C : Finset ℕ => unifSplit C i)).comp hm
  | succ n =>
    exact (measurable_of_countable (fun p : ℕ × Finset ℕ × Finset ℕ => positiveSplit p.1 p.2.1 p.2.2 i)).comp
      ((s.measurable_stage n).prodMk (hm.prodMk (s.measurable_candidates n)))

theorem measurable_transition (i : ℕ) : Measurable (fun T => s.transition T i) := by
  have hp : Measurable (fun p : ℕ × Tree => s.splitAt p.1 p.2 i) :=
    measurable_from_prod_countable_right (fun k => s.measurable_splitAt k i)
  exact hp.comp (s.measurable_rankCode.prodMk measurable_id)

/-- The extension at a childless root is arbitrary and never used on the
leafless models; this makes all choices total even on auxiliary Ulam tables. -/
def childLaw (T : Tree) : PMF ℕ := by
  classical
  by_cases h : 0 < T []
  · apply PMF.ofFinset (fun i => ENNReal.ofReal (s.transition T i)) (Finset.range (T []))
    · rw [← ENNReal.ofReal_sum_of_nonneg (fun i hi => (s.transition_pos T (Finset.mem_range.mp hi)).le),s.transition_sum T h,ENNReal.ofReal_one]
    · intro i hi; rw [s.transition_off T (Nat.le_of_not_gt (fun hl => hi (Finset.mem_range.mpr hl))),ENNReal.ofReal_zero]
  · exact PMF.pure 0

theorem childLaw_apply (T : Tree) (h : 0 < T []) (i : ℕ) :
    s.childLaw T i = ENNReal.ofReal (s.transition T i) := by simp [childLaw,h]

theorem measurable_childLaw (i : ℕ) : Measurable (fun T => s.childLaw T i) := by
  have he (T : Tree) : s.childLaw T i = if 0 < T [] then ENNReal.ofReal (s.transition T i) else (PMF.pure 0) i := by
    by_cases h : 0<T [] <;> simp [childLaw,h]
  simp_rw [he]
  exact (s.measurable_transition i).ennreal_ofReal.ite (measurableSet_lt measurable_const (measurable_pi_apply [])) measurable_const

#print axioms measurable_transition
#print axioms childLaw_apply
end
end KiwiLean.S0012.Schedule
