import KiwiLean.R404.RingRoughSignalSpace

/-! A prefix of the path indicators occupies one half-open interval of
length exactly its probability. Children of mass zero have an empty
interval, so the construction never conditions on a null event. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open scoped Classical Topology

variable (ν : Measure Tape)

theorem word_next (n : ℕ) (u v : Tape) :
    v ∈ word (n+1) u ↔ v ∈ word n u ∧ v n = u n := by
  constructor
  · intro h
    exact ⟨fun j hj => h j (by omega),h n (by omega)⟩
  rintro ⟨h,e⟩ j hj
  rcases Nat.lt_succ_iff.mp hj |>.eq_or_lt with rfl | lt
  · exact e
  exact h j lt

def first (n : ℕ) (u : Tape) := word n u ∩ {v | v n = false}

theorem first_measurable (n : ℕ) (u : Tape) : MeasurableSet (first n u) :=
  (word_measurable n u).inter ((measurableSet_singleton false).preimage (measurable_pi_apply n))

theorem first_eq (n : ℕ) (u : Tape) : first n u = word (n+1) (Function.update u n false) := by
  have eq : Function.update u n false ∈ word n u := fun j hj => Function.update_of_ne hj.ne ..
  ext v
  rw [word_next,word_eq eq,Function.update_self]
  rfl

theorem word_real [IsFiniteMeasure ν] (n : ℕ) (u : Tape) :
    ν.real (word (n+1) u) =
      if u n then ν.real (word n u) - ν.real (first n u) else ν.real (first n u) := by
  split
  · rename_i h
    rw [show word (n+1) u = word n u \ first n u by
      ext v
      rw [word_next,h]
      cases he : v n <;> simp [first,he]]
    exact measureReal_sdiff (inter_subset_left) (first_measurable ..)
  rename_i h
  rw [show word (n+1) u = first n u by
    ext v
    rw [word_next,Bool.eq_false_iff.mpr h];rfl]

def lower : ℕ → Tape → ℝ
  | 0, _ => 0
  | n+1, u => lower n u + if u n then ν.real (first n u) else 0

def splitAt (n : ℕ) (u : Tape) := lower ν n u + ν.real (first n u)
def bucket (n : ℕ) (u : Tape) := Ico (lower ν n u) (lower ν n u + ν.real (word n u))

theorem lower_eq {n : ℕ} {u v : Tape} (h : v ∈ word n u) : lower ν n v = lower ν n u := by
  induction n with
  | zero => rfl
  | succ n ih =>
    obtain ⟨old,last⟩ := (word_next ..).mp h
    rw [lower,lower,ih old,last,first,first,word_eq old]

theorem splitAt_eq {n : ℕ} {u v : Tape} (h : v ∈ word n u) : splitAt ν n v = splitAt ν n u := by
  unfold splitAt first
  rw [lower_eq ν h,word_eq h]

#print axioms word_real
#print axioms lower_eq
end KiwiLean.R404.GPSRoom.Signals
