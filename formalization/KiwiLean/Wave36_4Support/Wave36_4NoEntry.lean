module

public import Mathlib.Data.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Tactic

@[expose] public section

namespace KiwiLean.Wave36_4

/-- A right jump goes to the mark from its nearest particle on the left.
The proof below only needs local adjacency and an unoccupied mark. -/
structure RightJump (before after : Finset ℝ) where
  src : ℝ
  mark : ℝ
  src_mem : src ∈ before
  mark_new : mark ∉ before
  to_right : src < mark
  no_between : ∀ x ∈ before, ¬ (src < x ∧ x < mark)
  update : after = insert mark (before.erase src)

def PositiveInside (s : ℝ) (P : Finset ℝ) : Prop :=
  ∃ x ∈ P, 0 < x ∧ x < s

/-- With a stationary barrier particle, an occupied gap cannot empty;
an interior mark creates a particle if the gap was empty. These are
the two deterministic implications behind the empty rectangle test. -/
theorem rightJump_positive_inside_iff {s : ℝ} {a b : Finset ℝ} (t : RightJump a b)
    (hs : s ∈ a) (_hstationary : t.src ≠ s) :
    PositiveInside s b ↔ PositiveInside s a ∨ (0 < t.mark ∧ t.mark < s) := by
  classical
  constructor
  · rintro ⟨x,hx,hx0,hxs⟩
    rw [t.update,Finset.mem_insert] at hx
    rcases hx with rfl | hx
    · exact Or.inr ⟨hx0,hxs⟩
    · exact Or.inl ⟨x,(Finset.mem_erase.mp hx).2,hx0,hxs⟩
  · rintro (⟨x,hx,hx0,hxs⟩ | ⟨hm0,hms⟩)
    · by_cases h : x = t.src
      · have hsm : t.mark < s := by
          by_contra! hle
          have hne : t.mark ≠ s := fun H => t.mark_new (H.symm ▸ hs)
          exact t.no_between s hs ⟨h ▸ hxs,lt_of_le_of_ne hle hne.symm⟩
        exact ⟨t.mark,by exact (congrArg (fun P : Finset ℝ => t.mark ∈ P) t.update).mpr (by simp),(h ▸ hx0).trans t.to_right,hsm⟩
      · exact ⟨x,by rw [t.update]; exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨h,hx⟩),hx0,hxs⟩
    · exact ⟨t.mark,by exact (congrArg (fun P : Finset ℝ => t.mark ∈ P) t.update).mpr (by simp),hm0,hms⟩

theorem stationary_barrier_preserved {s : ℝ} {a b : Finset ℝ} (t : RightJump a b)
    (hs : s ∈ a) (hstationary : t.src ≠ s) : s ∈ b := by
  rw [t.update]
  exact Finset.mem_insert_of_mem (Finset.mem_erase.mpr ⟨hstationary.symm,hs⟩)

/-- When the tagged particle does not move, an initially empty
positive gap remains empty exactly when it receives no interior mark. -/
theorem empty_gap_iff_no_mark {s : ℝ} {a b : Finset ℝ} (t : RightJump a b)
    (hs : s ∈ a) (hstationary : t.src ≠ s) (h0 : ¬ PositiveInside s a) :
    (¬ PositiveInside s b) ↔ ¬ (0 < t.mark ∧ t.mark < s) := by
  rw [rightJump_positive_inside_iff t hs hstationary,not_or]
  simp [h0]


inductive StationaryBarrierTrace (s : ℝ) : Finset ℝ → List ℝ → Finset ℝ → Prop
  | nil (P : Finset ℝ) : StationaryBarrierTrace s P [] P
  | cons {P Q T : Finset ℝ} {ms : List ℝ} (t : RightJump P Q) (h : t.src ≠ s)
      (rest : StationaryBarrierTrace s Q ms T) :
      StationaryBarrierTrace s P (t.mark::ms) T

/-- All finite traces of a fixed barrier obey the empty-strip test. -/
theorem stationary_trace_gap_iff {s : ℝ} {P Q : Finset ℝ} {ms : List ℝ}
    (h : StationaryBarrierTrace s P ms Q) (hs : s ∈ P) :
    PositiveInside s Q ↔ PositiveInside s P ∨ ∃ m ∈ ms, 0 < m ∧ m < s := by
  induction h with
  | nil => simp
  | cons t h _ ih =>
    rw [ih (stationary_barrier_preserved t hs h),rightJump_positive_inside_iff t hs h]
    constructor
    · rintro ((hP | hm) | ⟨m,hm,hM⟩)
      · exact Or.inl hP
      · exact Or.inr ⟨t.mark,by simp,hm⟩
      · exact Or.inr ⟨m,by simp [hm],hM⟩
    · rintro (hP | ⟨m,hm,hM⟩)
      · exact Or.inl (Or.inl hP)
      · rcases List.mem_cons.mp hm with rfl | hm
        · exact Or.inl (Or.inr hM)
        · exact Or.inr ⟨m,hm,hM⟩


def FirstPositive (s : ℝ) (P : Finset ℝ) : Prop :=
  0 < s ∧ s ∈ P ∧ ¬ PositiveInside s P

theorem stationary_trace_preserves {s : ℝ} {a b : Finset ℝ} {ms : List ℝ}
    (h : StationaryBarrierTrace s a ms b) (hs : s ∈ a) : s ∈ b := by
  induction h with
  | nil => exact hs
  | cons t h _ ih => exact ih (stationary_barrier_preserved t hs h)

/-- The pathwise equivalence used in the tagged survival computation. -/
theorem first_positive_under_stationary_trace {s : ℝ} {a b : Finset ℝ} {ms : List ℝ}
    (h : StationaryBarrierTrace s a ms b) (hs : s ∈ a) :
    FirstPositive s b ↔ FirstPositive s a ∧ ¬ (∃ m ∈ ms, 0 < m ∧ m < s) := by
  rw [FirstPositive,FirstPositive,stationary_trace_gap_iff h hs,not_or]
  have hb := stationary_trace_preserves h hs
  tauto


theorem firstPositive_unique {P : Finset ℝ} {a b : ℝ} (ha : FirstPositive a P) (hb : FirstPositive b P) :
    a = b := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · exact hb.2.2 ⟨a,ha.2.1,ha.1,h⟩
  · exact ha.2.2 ⟨b,hb.2.1,hb.1,h⟩

/-- The time-reversed tag event can be read forward: the initial first
positive particle stays, the positive gap sees no mark, and its
coordinate is also the final first positive coordinate. -/
theorem first_tag_stays_equiv {P Q : Finset ℝ} {marks : List ℝ} {s r : ℝ}
    (hs : FirstPositive s P) (hr : FirstPositive r Q) :
    (r ∈ P ∧ StationaryBarrierTrace r P marks Q) ↔
      StationaryBarrierTrace s P marks Q ∧
        ¬ (∃ m ∈ marks, 0 < m ∧ m < s) ∧ r = s := by
  constructor
  · rintro ⟨hP,h⟩
    obtain ⟨hR,hNo⟩ := (first_positive_under_stationary_trace h hP).mp hr
    have H := firstPositive_unique hR hs
    exact ⟨H ▸ h,H ▸ hNo,H⟩
  · rintro ⟨h,_,rfl⟩
    exact ⟨hs.2.1,h⟩

#print axioms first_tag_stays_equiv
end KiwiLean.Wave36_4
