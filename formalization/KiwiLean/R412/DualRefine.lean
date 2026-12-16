import KiwiLean.R412.QuadraticStep

/-!
# R412: the inner loop of the adaptive search

One call to a linear minimizer and one rational convex combination
per step. The stopping criterion is a dual gap, not an inaccessible
distance to the true projection or to the unknown witness.
-/

set_option autoImplicit false

namespace KiwiLean.R412.Adaptive

variable {m A : ℕ} {y a w z b : Point m}

structure LinearOracle (P : Point m → Prop) (lp : Point m → Point m) : Prop where
  bounded : ∀ x, P x → ∀ i, |x i| ≤ 2
  convex : ∀ x v t, P x → P v → 0 ≤ t → t ≤ 1 → P (move x v t)
  feasible : ∀ c, P (lp c)
  best : ∀ c v, P v → dot c (lp c) ≤ dot c v

def inner (m A : ℕ) := 16384*m*A^2+1

def correct (lp : Point m → Point m) (A : ℕ) (z : Point m) : ℕ → Point m → Option (Point m)
  | 0, _ => none
  | fuel+1, b =>
    let v := lp (direction b z)
    if tolerance A < gap b z v then correct lp A z fuel (move b v (step m A)) else some b

theorem inner_budget (hm : 0 < m) (hA : 0 < A) :
    4*tolerance A < inner m A * (step m A * tolerance A) := by
  have hh : (16384*(m:ℚ)*A^2)*step m A = 4 := by
    unfold step tolerance
    field_simp
    norm_num
  have hp := (step_bounds hm hA).1
  have he : 0 < tolerance A := by unfold tolerance; positivity
  unfold inner
  push_cast
  linarith [mul_pos hp he,congrArg (fun t => t * tolerance A) hh]

namespace LinearOracle

variable {P : Point m → Prop} {lp : Point m → Point m} (H : LinearOracle P lp)

include H in
theorem stopped (hw : P w) (hs : ¬tolerance A < gap b z (lp (direction b z))) :
    sq b w ≤ sq z w + 2*tolerance A := by
  have hh : gap b z w ≤ tolerance A := by
    apply le_trans _ (le_of_not_gt hs)
    exact sub_le_sub_left (H.best _ _ hw) _
  linarith [gap_identity b z w,sq_nonnegative b z]

include H

theorem correct_success (hm : 0 < m) (hA : 0 < A) (fuel : ℕ) (hb : P b)
    (hu : sq b z < fuel * (step m A * tolerance A)) :
    ∃ b', correct lp A z fuel b = some b' ∧ P b' ∧
      ∀ w, P w → sq b' w ≤ sq z w + 2*tolerance A := by
  induction fuel generalizing b with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hu
    exact (hu.not_ge (sq_nonnegative b z)).elim
  | succ n ih =>
    let v := lp (direction b z)
    have hv : P v := H.feasible _
    rw [correct]
    by_cases h : tolerance A < gap b z v
    · have hdiam := box_bound (H.bounded b hb) (H.bounded v hv)
      obtain ⟨hl,hr,_⟩ := step_bounds hm hA
      rw [Nat.cast_succ,add_mul,one_mul] at hu
      have hh := move_saves hm hA hdiam h
      rw [ite_eq_left h]
      exact ih (H.convex _ _ _ hb hv hl.le hr) (by linarith)
    rw [ite_eq_right h]
    exact ⟨b,rfl,hb,fun w hw => H.stopped hw h⟩

theorem restart (hm : 0 < m) (hA : 0 < A) (hy : P y) (hw : P w)
    (ha : Failed A y a w) :
    ∃ y', correct lp A (target y a A) (inner m A) y = some y' ∧ P y' ∧
      sq y' w + 2*tolerance A < sq y w := by
  obtain ⟨b,hb,hb',hh⟩ := H.correct_success hm hA (inner m A) hy
    ((start_distance hA y ha.bounded).trans_lt (inner_budget hm hA))
  exact ⟨b,hb,hb',by linarith [hh w hw,ha.improves hA]⟩

end LinearOracle
end KiwiLean.R412.Adaptive
