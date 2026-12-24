import KiwiLean.P25b.StageCount
import KiwiLean.P25b.DecodeLinks

/-! R408 §§6–7. Turn the bounds established at successive stages
into actual finite tags. No counter is truncated. -/
namespace KiwiLean.P25b.Surgery
open Event Decode
set_option autoImplicit false

variable {N T : ℕ}

theorem bound_mono (T : ℕ) : Monotone (bound T) := by
  apply monotone_nat_of_le_succ
  intro i
  rw [bound,Nat.succ_mul]
  omega

def Limited (T N : ℕ) (w : List Event) := ∀ k, k ≤ N → count k w ≤ bound T k

theorem Limited.zero (T : ℕ) (w : List Event) : Limited T 0 w := by
  intro k hk
  obtain rfl : k = 0 := by omega
  induction w with
  | nil => exact le_rfl
  | cons x w ih => cases x <;> simpa [count]

theorem Limited.next {w : List Event} (h : Limited T N w) (s : Stopped N T w) :
    Limited T (N+1) w := by
  intro k hk
  rcases hk.eq_or_lt with rfl|lt
  · exact next_bound (h N le_rfl) s
  exact h k (by omega)

theorem Limited.project {w v : List Event} (h : Limited T N w)
    (p : ∀ k, k ≤ N → Projects k v w) : Limited T N v :=
  fun k le => (p k le).preserve.trans (h k le)

def visit (h : ℕ) (b : Bool) (w : List Event) :=
  node h :: (if b then reset h :: w else w)

def tagged (h : Fin N) (b : Bool) (w : List Event)
    (ok : Limited T N (visit h b w)) : Tag N (bound T N+1) where
  level := h
  head := b
  depth := ⟨count N (visit h b w) - 1,by have := ok N le_rfl; omega⟩
  count k := ⟨count k (visit h b w),Nat.lt_succ_of_le
    ((ok k k.isLt.le).trans (bound_mono T k.isLt.le))⟩

theorem tagged_root (h : Fin N) (ok : Limited T N (visit h false [])) :
    (tagged h false [] ok).depth.val = 0 := by
  simp [tagged,visit,count,h.isLt]

theorem tagged_edge (h j : Fin N) (a b : Bool) (w : List Event)
    (ok : Limited T N (visit h a w))
    (ok' : Limited T N (visit j b (visit h a w))) :
    Edge (tagged h a w ok) (tagged j b _ ok') := by
  let v := visit h a w
  have positive : 0 < count N v := by
    unfold v visit
    rw [count,ite_eq_left h.isLt]
    omega
  constructor
  · intro high
    have rb : b = false := by
      cases b
      · rfl
      simp only [Tag.priority,tagged,↓reduceIte] at high
      omega
    change count N (visit j b v) - 1 = count N v - 1 + 1
    rw [rb]
    simp only [visit,Bool.false_eq_true,↓reduceIte,count,ite_eq_left j.isLt]
    omega
  intro k high
  change count k (visit j b v) = count k v + if j < k then 1 else 0
  cases b
  · simp [visit,count]
  simp only [Tag.priority,tagged,↓reduceIte] at high
  simp only [visit,↓reduceIte,count,Fin.lt_def,ite_eq_right (not_lt.mpr high)]

#print axioms tagged_edge
end KiwiLean.P25b.Surgery
