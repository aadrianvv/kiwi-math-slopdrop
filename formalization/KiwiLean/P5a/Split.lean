module
public import KiwiLean.P5a.Grid

/-! The selected split, with the error test applied only to the chosen profile. -/
@[expose] public section
namespace KiwiLean.P5a.Query

open Finset
noncomputable section

def box (k m : ℕ) := (range k) ×ˢ (Icc 1 (2*m))

namespace Window
variable {k m h : ℕ} {δ : ℝ}

def chosen (w : Window k m h δ) (x : Grid → ℕ) : Signs :=
  signs (w.schedule.plan.run (scanLength h) x)

def curve (w : Window k m h δ) (x : Grid → ℕ) := sampledSurvival (w.chosen x) δ h k

def count (w : Window k m h δ) (u : ℝ) (x : Grid → ℕ) (i : ℕ) :=
  stoppedCount (gridRows m (fun p y => y p)) (w.curve x) u i x

def reserve (w : Window k m h δ) (u : ℝ) (x : Grid → ℕ) (i : ℕ) :=
  (stoppedPrefix m (w.curve x) u i (w.count u x i)).val

def good (w : Window k m h δ) (u : ℝ) (x : Grid → ℕ) : Prop :=
  ∀ i < k, |(w.count u x i : ℝ) - m * w.curve x i| ≤ u

open Classical in
def child (w : Window k m h δ) (u : ℝ) (x : Grid → ℕ) (i : ℕ) :=
  if w.good u x then w.count u x i - w.reserve u x i else 0

def queried (w : Window k m h δ) (x : Grid → ℕ) (p : Grid) : Prop :=
  ∃ i < scanLength h, p ∈ w.schedule.plan.cells i x

def keep (w : Window k m h δ) (u : ℝ) (p : Grid) (x : Grid → ℕ) : Prop :=
  ¬ w.queried x p ∧ p.2 ≤ w.reserve u x p.1

variable (w : Window k m h δ)

theorem count_eq {Ω : Type*} (u : ℝ) (Z : Grid → Ω → ℕ) (ω : Ω) (i : ℕ) :
    w.count u (array Z ω) i =
      stoppedCount (gridRows m Z) (w.curve (array Z ω)) u i ω := by
  induction i with
  | zero => rfl
  | succ i ih =>
    unfold count at ih ⊢
    rw [stoppedCount,stoppedCount,ih]
    rfl

theorem count_step (u : ℝ) (x : Grid → ℕ) (i : ℕ) :
    w.count u x (i+1) =
      reservedGeneration (stoppedPrefix m (w.curve x) u i (w.count u x i))
        (fun j => x (i,j.val+1)) := by
  unfold count
  rw [stoppedCount]
  rfl

theorem measurable_curve_apply {β : Type*} [MeasurableSpace β] (F : (ℕ → ℝ) → ℕ → β)
    {c : (Grid → ℕ) → ℕ} (hc : Measurable c) :
    Measurable (fun x => F (w.curve x) (c x)) := by
  have hr := w.schedule.plan.measurable_run (scanLength h)
  exact (measurable_of_countable (fun z : History × ℕ =>
    F (sampledSurvival (signs z.1) δ h k) z.2)).comp (hr.prodMk hc)

theorem measurable_prefix (u : ℝ) (i : ℕ) (hc : Measurable (fun x => w.count u x i)) :
    Measurable (fun x => stoppedPrefix m (w.curve x) u i (w.count u x i)) :=
  w.measurable_curve_apply (fun r => stoppedPrefix m r u i) hc

theorem measurable_count (u : ℝ) (i : ℕ) : Measurable (fun x => w.count u x i) := by
  induction i with
  | zero => simp [count,stoppedCount]
  | succ i ih =>
    simp_rw [count_step]
    have hr : Measurable (fun (x : Grid → ℕ) (j : Fin (2*m)) => x (i,j.val+1)) :=
      Measurable.of_eval fun _ => measurable_pi_apply _
    exact (measurable_of_countable (Function.uncurry (reservedGeneration (m := m)))).comp
      ((w.measurable_prefix u i ih).prodMk hr)

theorem measurable_reserve (u : ℝ) (i : ℕ) : Measurable (fun x => w.reserve u x i) :=
  (measurable_of_countable Fin.val).comp (w.measurable_prefix u i (w.measurable_count u i))

theorem measurable_good (u : ℝ) : MeasurableSet {x | w.good u x} := by
  simp only [good,Set.ofPred_forall]
  refine MeasurableSet.iInter fun i => MeasurableSet.iInter fun _ => ?_
  have hr := w.schedule.plan.measurable_run (scanLength h)
  apply measurableSet_le _ measurable_const
  exact (measurable_of_countable fun z : History × ℕ =>
    |(z.2:ℝ) - m * sampledSurvival (signs z.1) δ h k i|).comp
      (hr.prodMk (w.measurable_count u i))

theorem measurable_child (u : ℝ) (i : ℕ) : Measurable (fun x => w.child u x i) := by
  classical
  exact Measurable.ite (w.measurable_good u)
    ((measurable_of_countable (fun z : ℕ × ℕ => z.1 - z.2)).comp
      ((w.measurable_count u i).prodMk (w.measurable_reserve u i))) measurable_const

end Window
end
end KiwiLean.P5a.Query
