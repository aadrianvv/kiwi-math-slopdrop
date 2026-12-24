import KiwiLean.P25b.DecodeGap

/-! R408 §6. Count displayed nodes below a threshold since the last
elastic edge below that threshold. Paths are listed from the current
node back to the root. An elastic head contributes its level before
the incoming reset. -/
namespace KiwiLean.P25b.Surgery
set_option autoImplicit false

inductive Event
  | node (level : ℕ)
  | reset (level : ℕ)

open Event

def count (k : ℕ) : List Event → ℕ
  | [] => 0
  | node h :: w => count k w + if h < k then 1 else 0
  | reset h :: w => if h < k then 0 else count k w

/-- Number of k occurrences in the current neighbourhood. -/
def streak (k : ℕ) : List Event → ℕ
  | [] => 0
  | node h :: w => if h < k then 0 else streak k w + if h = k then 1 else 0
  | reset h :: w => if h ≤ k then 0 else streak k w

def bound (T : ℕ) : ℕ → ℕ
  | 0 => 0
  | k+1 => T + (T+1)*bound T k

def Stopped (k T : ℕ) (w : List Event) := ∀ v, v <:+ w → streak k v ≤ T

theorem estimate (k T : ℕ) (w : List Event) (h : Stopped k T w) :
    count (k+1) w ≤ streak k w + (T+1)*count k w := by
  induction w with
  | nil => simp [count,streak]
  | cons x w ih =>
    have prev : Stopped k T w := fun v sub => h v (sub.trans (List.suffix_cons _ _))
    specialize ih prev
    cases x with
    | node l =>
      have := prev w (List.suffix_refl w)
      simp only [count,streak]
      rcases lt_trichotomy l k with lt|rfl|gt
      · rw [ite_eq_left lt,ite_eq_left (show l < k+1 by omega),ite_eq_left lt,Nat.mul_add,Nat.mul_one]
        omega
      · simp only [lt_self_iff_false,↓reduceIte,Nat.lt_succ_self,add_zero]
        omega
      rw [ite_eq_right (not_lt.mpr gt.le),ite_eq_right (by omega : ¬ l < k+1),
        ite_eq_right (not_lt.mpr gt.le),ite_eq_right gt.ne']
      simpa only [add_zero] using ih
    | reset l =>
      by_cases le : l ≤ k
      · rw [count,ite_eq_left (show l < k+1 by omega)]
        exact Nat.zero_le _
      simp only [count,streak,ite_eq_right le,ite_eq_right (by omega : ¬l < k),
        ite_eq_right (by omega : ¬l < k+1)]
      exact ih

theorem next_bound {k T : ℕ} {w : List Event} (old : count k w ≤ bound T k)
    (stop : Stopped k T w) : count (k+1) w ≤ bound T (k+1) :=
  (estimate k T w stop).trans (Nat.add_le_add (stop w (List.suffix_refl _))
    (Nat.mul_le_mul_left _ old))

/-- Pruning may suppress any displayed node. Later surgery adds only
nodes and reset edges above the thresholds already processed. -/
inductive Projects (k : ℕ) : List Event → List Event → Prop
  | nil : Projects k [] []
  | keep {u w} (x) : Projects k u w → Projects k (x::u) (x::w)
  | drop {u w} (h) : Projects k u w → Projects k u (node h::w)
  | extra {u w h} : k ≤ h → Projects k u w → Projects k (node h::u) w
  | cut {u w h} : k ≤ h → Projects k u w → Projects k (reset h::u) w

theorem Projects.preserve {k : ℕ} {u w : List Event} (p : Projects k u w) :
    count k u ≤ count k w := by
  induction p with
  | nil => exact le_rfl
  | keep x _ ih =>
    cases x with
    | node => exact Nat.add_le_add_right ih _
    | reset h =>
      by_cases lt : h < k <;> simp [count,lt,ih]
  | drop _ _ ih => exact ih.trans (Nat.le_add_right ..)
  | extra le _ ih => simpa only [count,ite_eq_right (not_lt.mpr le),add_zero]
  | cut le _ ih => simpa only [count,ite_eq_right (not_lt.mpr le)]

#print axioms next_bound
#print axioms Projects.preserve
end KiwiLean.P25b.Surgery
