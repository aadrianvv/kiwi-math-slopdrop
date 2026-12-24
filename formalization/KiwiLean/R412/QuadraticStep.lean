import Mathlib.Algebra.Order.Field.Rat
import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# R412 §9, POLYLOG §8: rational quadratic potential

Instead of explicitly computing a Euclidean projection, it suffices to
stop the linear-oracle iteration when its dual gap is small. This gives
the same decrease against every witness, by a quadratic identity over
the rationals. A constant step yields polynomially many LP calls.
-/

set_option autoImplicit false
open Finset

namespace KiwiLean.R412.Adaptive

abbrev Point (m : ℕ) := Fin m → ℚ

variable {m A : ℕ} {x y w a b z v : Point m}

def dot (x y : Point m) := ∑ i, x i * y i
def sq (x y : Point m) := ∑ i, (x i - y i)^2
def direction (x z : Point m) : Point m := fun i => x i - z i
def gap (x z v : Point m) := dot (direction x z) x - dot (direction x z) v
def move (x v : Point m) (t : ℚ) : Point m := fun i => x i + t*(v i-x i)

def shift (A : ℕ) := 1 / (8*(A:ℚ)^2)
def tolerance (A : ℕ) := 1 / (256*(A:ℚ)^2)
def step (m A : ℕ) := tolerance A / (16*m)
def target (y a : Point m) (A : ℕ) : Point m := fun i => y i - shift A * a i

theorem sq_nonnegative (x y : Point m) : 0 ≤ sq x y := sum_nonneg fun _ _ => sq_nonneg _

theorem box_bound (hx : ∀ i, |x i| ≤ 2) (hy : ∀ i, |y i| ≤ 2) :
    sq x y ≤ 16*m := by
  calc
    _ ≤ ∑ _ : Fin m, (4:ℚ)^2 := by
      refine sum_le_sum fun i _ => ?_
      obtain ⟨hl,hu⟩ := abs_le.mp (hx i)
      obtain ⟨hl',hu'⟩ := abs_le.mp (hy i)
      exact sq_le_sq' (by linarith) (by linarith)
    _ = _ := by rw [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]; ring

theorem gap_identity (x z w : Point m) :
    sq x w + sq x z = sq z w + 2 * gap x z w := by
  unfold sq gap dot direction
  rw [← sum_add_distrib,← sum_sub_distrib,mul_sum,← sum_add_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem move_identity (x z v : Point m) (t : ℚ) :
    sq (move x v t) z = sq x z + t^2*sq x v - 2*t*gap x z v := by
  unfold sq move gap dot direction
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

theorem target_identity (y a w : Point m) (A : ℕ) :
    sq (target y a A) w = sq y w + (shift A)^2 * dot a a -
      2*shift A * (dot a y-dot a w) := by
  unfold sq target dot
  rw [← sum_sub_distrib,mul_sum,mul_sum,← sum_add_distrib,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => by ring

structure Failed (A : ℕ) (y a w : Point m) : Prop where
  violated : 1/8 < dot a y
  valid : dot a w ≤ 0
  bounded : dot a a ≤ (A:ℚ)^2

theorem shift_bound (hA : 0 < A) (ha : dot a a ≤ (A:ℚ)^2) :
    (shift A)^2 * dot a a ≤ 4*tolerance A := by
  apply le_trans (mul_le_mul_of_nonneg_left ha (sq_nonneg _))
  unfold shift tolerance
  field_simp
  norm_num

theorem start_distance (hA : 0 < A) (y : Point m) (ha : dot a a ≤ (A:ℚ)^2) :
    sq y (target y a A) ≤ 4*tolerance A := by
  have he : sq y (target y a A) = (shift A)^2 * dot a a := by
    unfold sq target dot
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  exact he.le.trans (shift_bound hA ha)

theorem Failed.improves (h : Failed A y a w) (hA : 0 < A) :
    sq (target y a A) w + 4*tolerance A < sq y w := by
  rw [target_identity]
  have hs : 0 < shift A := by unfold shift; positivity
  have hd : (1:ℚ)/8 < dot a y - dot a w := by linarith [h.violated,h.valid]
  have he : 2*shift A * (1/8) = 8*tolerance A := by
    unfold shift tolerance
    ring
  linarith [shift_bound hA h.bounded,mul_lt_mul_of_pos_left hd
    (by positivity : 0 < 2*shift A)]

theorem step_bounds (hm : 0 < m) (hA : 0 < A) :
    0 < step m A ∧ step m A ≤ 1 ∧ step m A * (16*m) = tolerance A := by
  have ha : (1:ℚ) ≤ A := by exact_mod_cast hA
  have hn : (1:ℚ) ≤ m := by exact_mod_cast hm
  have ht : tolerance A ≤ 1 := by
    unfold tolerance
    rw [div_le_iff₀ (by positivity)]
    nlinarith
  unfold step
  exact ⟨by unfold tolerance; positivity,(div_le_iff₀ (by positivity)).mpr (by linarith),
    div_mul_cancel₀ _ (by positivity)⟩

/-- One step strictly decreases the quadratic objective whenever the
dual violation exceeds the chosen threshold. -/
theorem move_saves (hm : 0 < m) (hA : 0 < A) (hd : sq b v ≤ 16*m)
    (hg : tolerance A < gap b z v) :
    sq (move b v (step m A)) z + step m A * tolerance A < sq b z := by
  obtain ⟨hs,_,he⟩ := step_bounds hm hA
  rw [move_identity]
  have hu : step m A * sq b v ≤ tolerance A :=
    (mul_le_mul_of_nonneg_left hd hs.le).trans he.le
  linarith [mul_le_mul_of_nonneg_left hu hs.le,mul_lt_mul_of_pos_left hg hs]

end KiwiLean.R412.Adaptive
