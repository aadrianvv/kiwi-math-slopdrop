import KiwiLean.R404.Dec26OrdinaryWeakMatch
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Data.Nat.Find

/-! A single sequence of two-coordinate couplings prices every threshold.
Only a countable diagonal at deterministic probabilities is used. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryCouple
open TopologicalSpace Set Filter MeasureTheory Metric
open scoped ENNReal Topology Function
variable {E : Type*} [MetricSpace E] [SeparableSpace E] [MeasurableSpace E] [BorelSpace E]

theorem couplings_from_weak {P : ProbabilityMeasure E} {Pn : ℕ → ProbabilityMeasure E}
    (conv : Tendsto Pn atTop (𝓝 P)) : ∃ t : ℕ → ProbabilityMeasure (E × E),
    (∀ n, (t n).toMeasure.fst = P.toMeasure) ∧ (∀ n, (t n).toMeasure.snd = (Pn n).toMeasure) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (t n).toMeasure {z | ε ≤ dist z.1 z.2}) atTop (𝓝 0) := by
  classical
  let eta (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have eta_pos (j : ℕ) : 0 < eta j := by dsimp [eta]; positivity
  have decay : Tendsto eta atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  let win (j n : ℕ) (t : ProbabilityMeasure (E × E)) :=
    t.toMeasure.fst = P.toMeasure ∧ t.toMeasure.snd = (Pn n).toMeasure ∧
    t.toMeasure {z | eta j ≤ dist z.1 z.2} ≤ ENNReal.ofReal (eta j)
  have each (j : ℕ) : ∀ᶠ n in atTop, ∃ t, win j n t := by
    have d : 1 - ENNReal.ofReal (eta j) < (1 : ℝ≥0∞) := ENNReal.sub_lt_self
      ENNReal.one_ne_top one_ne_zero (ENNReal.ofReal_ne_zero_iff.mpr (eta_pos j))
    filter_upwards [eventually_couple_above conv (eta_pos j) d] with n near
    obtain ⟨t,tl,tr,m⟩ := near
    have e : {z : E × E | eta j ≤ dist z.1 z.2} = {z | dist z.1 z.2 < eta j}ᶜ := by
      ext z; simp
    refine ⟨t,tl,tr,?_⟩
    rw [e,measure_compl (measurableSet_lt (measurable_fst.dist measurable_snd) measurable_const)
      (measure_ne_top _ _),measure_univ]
    exact tsub_le_iff_tsub_le.mp m.le
  choose N ok using fun j => eventually_atTop.mp (each j)
  let k (n : ℕ) := Nat.findGreatest (fun j => N j ≤ n) n
  have large : Tendsto k atTop atTop := by
    apply Filter.tendsto_atTop.mpr
    intro j
    filter_upwards [eventually_ge_atTop j,eventually_ge_atTop (N j)] with n a b
    exact Nat.le_findGreatest a b
  have pick (n : ℕ) : ∃ t : ProbabilityMeasure (E × E),
      t.toMeasure.fst = P.toMeasure ∧ t.toMeasure.snd = (Pn n).toMeasure ∧
      (N 0 ≤ n → win (k n) n t) := by
    by_cases h : N 0 ≤ n
    · obtain ⟨t,ht⟩ := ok (k n) n (Nat.findGreatest_spec (P := fun j => N j ≤ n) (Nat.zero_le n) h)
      exact ⟨t,ht.1,ht.2.1,fun _ => ht⟩
    · use ⟨P.toMeasure.prod (Pn n).toMeasure,inferInstance⟩
      exact ⟨by simp [Measure.fst],by simp [Measure.snd],fun hh => (h hh).elim⟩
  choose t tl tr ht using pick
  refine ⟨t,tl,tr,?_⟩
  intro ε ep
  have small : Tendsto (fun n => ENNReal.ofReal (eta (k n))) atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_zero,Function.comp_def] using ENNReal.continuous_ofReal.continuousAt.tendsto.comp
      (decay.comp large)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds small
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_ge_atTop (N 0),(decay.comp large).eventually_lt_const ep] with n h hn
  exact (measure_mono (fun _ hz => hn.le.trans hz)).trans (ht n h).2.2

#print axioms couplings_from_weak
end KiwiLean.R404.OrdinaryCouple
end

