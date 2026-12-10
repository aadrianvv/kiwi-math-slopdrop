module

public import KiwiLean.AuditC3Statistic
public import KiwiLean.AuditC3Chosen
public import KiwiLean.AuditC3Probability

@[expose] public section
namespace KiwiLean.AuditC3
open MeasureTheory Set
open scoped unitInterval Classical

theorem chosen_refresh {V : Type*} [DecidableEq V] (G : SimpleGraph V) (v : V)
    (x : I) (y : V → I) :
    chosen G (Function.update y v x) v ↔ chosenByFlags G v (lowerFlags x y) := by
  apply exists_congr
  intro u
  simp only [inClosed, lowerFlags, decide_eq_true_eq, Function.update_self]
  rw [G.adj_comm u v]
  apply and_congr_right
  intro _
  apply forall_congr'
  intro w
  rw [eq_comm (a := u) (b := w)]
  by_cases h : w = v <;> simp [h]

/-- The graph comparison probability is for the actual iid uniform labels
of the graph, with no independence assumed between different neighborhoods. -/
theorem chosenProbability_eq_bernoulli {V : Type*} [Fintype V] (G : SimpleGraph V) (v : V) :
    chosenProbability G v = ∫ x in (0:ℝ)..1, bernoulliProb x (chosenByFlags G v) := by
  classical
  let A : Set (I × (V → I)) := {p | chosenByFlags G v (lowerFlags p.1 p.2)}
  have hA : MeasurableSet A :=
    measurable_lowerFlags (Set.toFinite {b | chosenByFlags G v b}).measurableSet
  have hp := (refresh_preserves v).measure_preimage (measurableSet_chosen G v).nullMeasurableSet
  have he : (fun p : I × (V → I) => Function.update p.2 v p.1) ⁻¹' {y | chosen G y v} = A := by
    ext p
    exact chosen_refresh G v p.1 p.2
  rw [he] at hp
  change (volume {y | chosen G y v}).toReal = _
  rw [← hp]
  change volume.real A = _
  rw [← integral_indicator_one hA, Measure.volume_eq_prod]
  have hi : Integrable (A.indicator (1 : (I × (V → I)) → ℝ)) (volume.prod volume) :=
    (integrable_const (1:ℝ)).indicator hA
  rw [integral_prod _ hi, intervalIntegral.integral_of_le (by norm_num),
    ← integral_Icc_eq_integral_Ioc, ← integral_subtype measurableSet_Icc]
  apply integral_congr_ae
  filter_upwards with x
  have hf : MeasurableSet {y : V → I | chosenByFlags G v (lowerFlags x y)} :=
    (measurable_const.prodMk measurable_id) hA
  calc
    _ = volume.real {y : V → I | chosenByFlags G v (lowerFlags x y)} := integral_indicator_one hf
    _ = _ := by
      rw [lowerFlags_event_volume]
      apply Finset.sum_congr rfl
      intro b _
      by_cases h : chosenByFlags G v b <;> simp [bernoulliWeight,eventValue,h]

#print axioms chosenProbability_eq_bernoulli
end KiwiLean.AuditC3
