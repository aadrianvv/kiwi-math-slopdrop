import KiwiLean.S0009.Matches
import KiwiLean.S0009.PastSplit
import KiwiLean.S0009.GoodKilled

/-! Gluing the good past and the marked continuation. Every
competitor at least two spatial units behind the crossing loses
by at least one full unit of occupation, including the time-zero
visit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory ProbabilityTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)

lemma outside_zero {w : Word} {x : ℝ} (f : w ∉ V.Far x) {z : ℤ} (b : x ≤ V.dist z) :
    V.height w z = 0 := by
  have E : localCount w z = 0 := by
    by_contra! h
    obtain ⟨u,hu,v,rfl⟩ := tick_split (k := 1) (S := {z}) (Nat.pos_of_ne_zero h)
    exact f ⟨u,v,rfl,by rw [(tick_one.mp hu).2];exact b⟩
  simp [height,E]

lemma past_low {x : ℝ} (p : 128 ≤ x) {h : ℕ} {u v : Word} (e : u ∈ pass h)
    (a : u ∈ V.GoodPast x h) {r : ℕ} (b : v ∈ V.GoodKilled x r)
    {z : ℤ} (l : z*V.speed ≤ h*V.speed-2) :
    V.height (u++v) z < x-2 := by
  have H : V.height (u++v) z = V.height u z + V.height v (z-h) := by
    simp only [height,localCount_append,e.1,Nat.cast_add,mul_add]
  rw [H]
  rcases le_or_gt (h*V.speed-4*x) (z*V.speed) with f|f
  · have L := b.2.2.2 (z-h) (by push_cast;linarith)
    linarith [a.2 z f]
  have B : 4*x ≤ V.dist (z-h) := by
    unfold dist
    rw [←Int.cast_natCast,Int.natCast_natAbs,Int.cast_abs,Int.cast_sub,Int.cast_natCast]
    linarith [mul_le_mul_of_nonneg_right (neg_le_abs ((z:ℝ)-h)) V.speed_pos.le]
  rw [V.outside_zero b.2.2.1 B,add_zero]
  exact a.1 z

lemma past_ahead {x : ℝ} (p : 128 ≤ x) {h : ℕ} {u v : Word} (e : u ∈ pass h)
    (a : u ∈ V.GoodPast x h) {r : ℕ} (b : v ∈ V.GoodKilled x r)
    {path : Path} (m : Matches (u++v) path) {t : ℝ} {k : ℕ} (tp : t*V.speed ≤ h*V.speed-2)
    (kp : k*V.speed ≤ 1) : Ahead path (u++v).length t k := by
  obtain ⟨z,_,_,hz⟩ := b.1.2.2.2
  have L : x ≤ V.height (u++v) (z+h) := by
    apply hz.trans
    unfold height
    rw [localCount_append,e.1,add_sub_cancel_right]
    exact mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (Nat.le_add_left _ _)) V.speed_pos.le
  refine ⟨z+h,fun y hy => ?_⟩
  have D := V.past_low p e a b ((mul_le_mul_of_nonneg_right hy V.speed_pos.le).trans tp)
  have B : visits path (u++v).length y ≤ localCount (u++v) y+1 := by rw [m.count_eq];split <;> omega
  have U : localCount (u++v) (z+h) ≤ visits path (u++v).length (z+h) := by
    rw [m.count_eq];omega
  apply lt_of_le_of_lt (Nat.add_le_add_right B k)
  apply lt_of_lt_of_le _ U
  apply Nat.cast_lt (α := ℝ) |>.mp
  apply lt_of_mul_lt_mul_left _ V.speed_pos.le
  push_cast
  unfold height at L D
  linarith [V.speed_lt]

end Tilt
end KiwiLean.S0009
