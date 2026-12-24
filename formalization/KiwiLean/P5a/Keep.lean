module

public import KiwiLean.P5a.Split
public import KiwiLean.P5a.UnreadNoise

/-! A coordinate outside the query bands can be varied freely before its
own row is processed. In particular its reservation decision is independent
of its own generation count. -/
@[expose] public section
namespace KiwiLean.P5a.Query.Window

open Finset MeasureTheory ProbabilityTheory Classical
variable {k m h : ℕ} {δ : ℝ} (w : Window k m h δ)

theorem measurable_queried (p : Grid) : MeasurableSet {x | w.queried x p} := by
  simp only [queried,Set.ofPred_exists]
  refine MeasurableSet.iUnion fun i => ?_
  by_cases hi : i < scanLength h
  · simp only [hi,true_and]
    let B : Set History := {s | p ∈ Set.range (w.schedule.plan.band i s)}
    exact (Set.to_countable B).measurableSet.preimage (w.schedule.plan.measurable_run i)
  · simp [hi]

theorem measurable_keep (u : ℝ) (p : Grid) : MeasurableSet {x | w.keep u p x} :=
  (w.measurable_queried p).compl.inter (measurableSet_le measurable_const
    (w.measurable_reserve u p.1))

theorem untouched {x y : Grid → ℕ} {p : Grid} (hx : ¬w.queried x p)
    (he : ∀ q, q ≠ p → x q = y q) :
    ¬w.queried y p ∧ w.curve x = w.curve y := by
  have ha (j : ℕ) (hj : j ≤ scanLength h) :
      w.schedule.plan.run j y = w.schedule.plan.run j x :=
    w.schedule.plan.run_congr j fun i hi q hq =>
      he q (fun heq => hx ⟨i,hi.trans_le hj,heq ▸ hq⟩)
  constructor
  · rintro ⟨i,hi,hp⟩
    unfold QueryPlan.cells at hp
    rw [ha i hi.le] at hp
    exact hx ⟨i,hi,hp⟩
  · simp only [curve,chosen,ha _ le_rfl]

theorem keep_stable (u : ℝ) (p : Grid) (x y : Grid → ℕ)
    (he : ∀ q, q ≠ p → x q = y q) : w.keep u p x → w.keep u p y := by
  rintro ⟨hx,hp⟩
  obtain ⟨hy,hc⟩ := w.untouched hx he
  have hcount (i : ℕ) (hi : i ≤ p.1) : w.count u x i = w.count u y i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have hr : (fun j : Fin (2*m) => x (i,j.val+1)) = fun j => y (i,j.val+1) :=
        funext fun _ => he _ (fun h => (Nat.ne_of_lt hi) (congrArg Prod.fst h))
      rw [count_step,count_step,hc,ih (by omega),hr]
  refine ⟨hy,?_⟩
  unfold reserve at hp
  rw [hc,hcount _ le_rfl] at hp
  exact hp

theorem keep_congr (u : ℝ) (p : Grid) (x y : Grid → ℕ)
    (he : ∀ q, q ≠ p → x q = y q) : w.keep u p x ↔ w.keep u p y :=
  ⟨w.keep_stable u p x y he,w.keep_stable u p y x fun q hq => (he q hq).symm⟩

end KiwiLean.P5a.Query.Window
