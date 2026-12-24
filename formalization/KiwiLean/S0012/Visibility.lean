import KiwiLean.S0012.Tree
import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated

/-! Concrete bounded routes, observable visibility and the two intrinsic
route predicates. An observation can query ordinary descendant degrees but
may not pass through a marker with the designated barrier degree. -/
namespace KiwiLean.S0012
open Set MeasureTheory

structure Schedule where
  marker : ℕ → ℕ
  cap : ℕ → ℕ
  depth : ℕ → ℕ
  far : ℕ → ℕ

def way (B D : ℕ) (T : Tree) : Address → Prop
  | [] => T [] = D
  | i :: w => i < T [] ∧ T [] ≤ B ∧ way B D (below T [i]) w

theorem way_legal {B D : ℕ} {T : Tree} {w : Address} (h : way B D T w) : Legal T w := by
  induction w generalizing T with
  | nil => trivial
  | cons i w ih => exact ⟨h.1, ih h.2.2⟩

theorem measurableSet_way (B D : ℕ) (w : Address) : MeasurableSet {T : Tree | way B D T w} := by
  induction w with
  | nil => exact measurableSet_eq_fun (measurable_pi_apply []) measurable_const
  | cons i w ih =>
    exact (measurableSet_lt measurable_const (measurable_pi_apply [])).inter
      ((measurableSet_le (measurable_pi_apply []) measurable_const).inter
        (measurable_below [i] ih))

namespace Schedule
variable (s : Schedule)

def Visible (T : Tree) (n : ℕ) : Prop :=
  ∃ w : Address, w.length ≤ s.depth n ∧ way (s.cap n) (s.marker n) T w

theorem measurableSet_visible (n : ℕ) : MeasurableSet {T | s.Visible T n} := by
  simp only [Visible, ofPred_exists]
  exact MeasurableSet.iUnion (fun w => (show MeasurableSet {T : Tree | w.length ≤ s.depth n} by by_cases h : w.length ≤ s.depth n <;> simp [h]).inter (measurableSet_way _ _ w))

def CensoredOK (T : Tree) (n : ℕ) : Prop :=
  ∀ j, n < j → j < s.far n → ¬s.Visible T j

def FullOK (T : Tree) (n : ℕ) : Prop := ∀ j, n < j → ¬s.Visible T j

theorem measurableSet_censoredOK (n : ℕ) : MeasurableSet {T | s.CensoredOK T n} := by
  simp only [CensoredOK, ofPred_forall]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
    MeasurableSet.iInter (fun _ => (s.measurableSet_visible j).compl)))

theorem measurableSet_fullOK (n : ℕ) : MeasurableSet {T | s.FullOK T n} := by
  simp only [FullOK, ofPred_forall]
  exact MeasurableSet.iInter (fun j => MeasurableSet.iInter (fun _ =>
    (s.measurableSet_visible j).compl))

def route (test : Tree → Prop) (n : ℕ) (T : Tree) : Address → Prop
  | [] => T [] = s.marker n
  | i :: w => i < T [] ∧ T [] ≤ s.cap n ∧ test T ∧ route test n (below T [i]) w

theorem route_way {test : Tree → Prop} {n : ℕ} {T : Tree} {w : Address}
    (h : s.route test n T w) : way (s.cap n) (s.marker n) T w := by
  induction w generalizing T with
  | nil => exact h
  | cons i w ih => exact ⟨h.1,h.2.1,ih h.2.2.2⟩

def eligible (test : Tree → Prop) (n : ℕ) (T : Tree) : Prop :=
  ∃ w : Address, w.length ≤ s.depth n ∧ s.route test n T w

theorem measurableSet_route {test : Tree → Prop} (htest : MeasurableSet {T | test T})
    (n : ℕ) (w : Address) : MeasurableSet {T | s.route test n T w} := by
  induction w with
  | nil => exact measurableSet_eq_fun (measurable_pi_apply []) measurable_const
  | cons i w ih =>
    exact (measurableSet_lt measurable_const (measurable_pi_apply [])).inter
      ((measurableSet_le (measurable_pi_apply []) measurable_const).inter
        (htest.inter (measurable_below [i] ih)))

theorem measurableSet_eligible {test : Tree → Prop} (htest : MeasurableSet {T | test T})
    (n : ℕ) : MeasurableSet {T | s.eligible test n T} := by
  simp only [eligible, ofPred_exists]
  exact MeasurableSet.iUnion (fun w => (show MeasurableSet {T : Tree | w.length ≤ s.depth n} by by_cases h : w.length ≤ s.depth n <;> simp [h]).inter (s.measurableSet_route htest n w))

end Schedule

def observationsAgree (D : ℕ) (T U : Tree) : Address → Prop
  | [] => T [] = U []
  | i :: w => T [] = U [] ∧ (T [] ≠ D →
      observationsAgree D (below T [i]) (below U [i]) w)

def sameStopped (D : ℕ) (T U : Tree) : Prop := ∀ w, observationsAgree D T U w

theorem sameStopped_root {D : ℕ} {T U : Tree} (h : sameStopped D T U) :
    T [] = U [] := h []

theorem sameStopped_child {D : ℕ} {T U : Tree} (h : sameStopped D T U)
    (hx : T [] ≠ D) (i : ℕ) : sameStopped D (below T [i]) (below U [i]) :=
  fun w => (h (i :: w)).2 hx

theorem way_states {B D X : ℕ} (hBD : B < D) {T U : Tree}
    (h : sameStopped D T U) (w : Address) : way B X T w ↔ way B X U w := by
  induction w generalizing T U with
  | nil => change T [] = X ↔ U [] = X; rw [sameStopped_root h]
  | cons i w ih =>
    change (_ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _)
    have hroot := sameStopped_root h
    by_cases hB : T [] ≤ B
    · have hTU := sameStopped_child h (ne_of_lt (lt_of_le_of_lt hB hBD)) i
      rw [ih hTU, hroot]
    · have hB' : ¬ U [] ≤ B := hroot ▸ hB
      simp [hB,hB']

theorem Schedule.visible_states (s : Schedule) {n D : ℕ} (hD : s.cap n < D) {T U : Tree}
    (h : sameStopped D T U) : s.Visible T n ↔ s.Visible U n := by
  simp only [Schedule.Visible, way_states hD h]

theorem Schedule.censored_states (s : Schedule) {n : ℕ}
    (hc : ∀ j, n < j → j < s.far n → s.cap j < s.marker n)
    {T U : Tree} (h : sameStopped (s.marker n) T U) :
    s.CensoredOK T n ↔ s.CensoredOK U n := by
  constructor <;> intro H j hj hk
  · exact fun hz => H j hj hk ((s.visible_states (hc j hj hk) h).mpr hz)
  · exact fun hz => H j hj hk ((s.visible_states (hc j hj hk) h).mp hz)

theorem Schedule.censoredRoute_states (s : Schedule) {n : ℕ} (hD : s.cap n < s.marker n)
    (hc : ∀ j, n < j → j < s.far n → s.cap j < s.marker n)
    {T U : Tree} (h : sameStopped (s.marker n) T U) (w : Address) :
    s.route (fun Y => s.CensoredOK Y n) n T w ↔ s.route (fun Y => s.CensoredOK Y n) n U w := by
  induction w generalizing T U with
  | nil => change T [] = _ ↔ U [] = _; rw [sameStopped_root h]
  | cons i w ih =>
    change (_ ∧ _ ∧ _ ∧ _) ↔ (_ ∧ _ ∧ _ ∧ _)
    have hroot := sameStopped_root h
    by_cases hB : T [] ≤ s.cap n
    · have hTU := sameStopped_child h (ne_of_lt (lt_of_le_of_lt hB hD)) i
      dsimp only
      rw [ih hTU, s.censored_states hc h, hroot]
    · have hB' : ¬ U [] ≤ s.cap n := hroot ▸ hB
      simp [hB,hB']

#print axioms KiwiLean.S0012.Schedule.censoredRoute_states
end KiwiLean.S0012
