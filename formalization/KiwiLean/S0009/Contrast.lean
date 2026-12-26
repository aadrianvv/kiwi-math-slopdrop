import KiwiLean.S0009.ExcursionPenalty
import KiwiLean.S0009.Reach

/-! Scale occupation counts by the drift. A high count at one
site and a low count at a neighbour force an additional exponential
penalty depending on their scaled distance. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Tilt
variable (V : Tilt)
def height (w : Word) (z : ℤ) := V.speed * localCount w z

lemma height_nn (w : Word) (z : ℤ) : 0 ≤ V.height w z :=
  mul_nonneg V.speed_pos.le (Nat.cast_nonneg _)

lemma gap_words {z : ℤ} {n m : ℕ} {h : ℝ} (hn : 0 ≤ h) (e : z ≠ 0) :
    V.killed.law.real (Tick {0} n ∩ {v | localCount v z ≤ m}) ≤
      exp (h*m + n*(-V.speed-h+2*z.natAbs*h*(V.speed+h))) := by
  let A := Tick {0} n ∩ {v | localCount v z ≤ m}
  have T := tick_stop {0} n
  have K : Stop A := T.subset inter_subset_left
  have S : exp (-h) ≤ 1 := exp_le_one_iff.mpr (by linarith)
  have L := V.killed.mark_low K (z := z) (n := m) (fun _ hw => hw.2) (exp_pos (-h)).le S
  apply le_of_mul_le_mul_right _ (pow_pos (exp_pos (-h)) m)
  apply L.trans
  apply (measureReal_mono (show A ⊆ Tick {0} n from inter_subset_left)
    (V.killed.mark_finite _ S T)).trans
  rw [V.killed.mark_returns,←Real.exp_nat_mul,←exp_add]
  apply (pow_le_pow_left₀ measureReal_nonneg (V.marked_bound e hn) n).trans
  rw [←Real.exp_nat_mul]
  exact exp_le_exp.mpr (by linarith)

lemma height_ticks {x : ℝ} (xp : 0 < x) :
    ∃ n : ℕ, V.speed*n ≤ x ∧ x ≤ V.speed*n + V.speed ∧
      ∀ w z, x ≤ V.height w z → n+1 ≤ localCount w z := by
  have sp := V.speed_pos
  obtain ⟨n,d⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ceil_pos.mpr (div_pos xp sp)).ne'
  have N : (n:ℝ) < x/V.speed := Nat.lt_ceil.mp (by omega)
  have U : x/V.speed ≤ (n:ℝ)+1 := by simpa only [d,Nat.cast_succ] using Nat.le_ceil (x/V.speed)
  refine ⟨n,by linarith [(lt_div_iff₀ sp).mp N],by linarith [(div_le_iff₀ sp).mp U],?_⟩
  intro w z p
  have Q : x/V.speed ≤ localCount w z := (div_le_iff₀ sp).mpr (by rw [mul_comm];exact p)
  exact_mod_cast N.trans_le Q

lemma gap_exp {z : ℤ} (e : z ≠ 0) {n m : ℕ} {x y k : ℝ}
    (xp : 1 ≤ x) (kn : 0 ≤ k) (lb : V.speed*n ≤ x)
    (ub : x ≤ V.speed*n + V.speed) (mub : V.speed*m ≤ y) :
    (k*V.speed)*m + n*(-V.speed-k*V.speed+2*z.natAbs*(k*V.speed)*(V.speed+k*V.speed)) ≤
      1-x-k*(x-y) + 3*z.natAbs*V.speed*k*(1+k)*x := by
  have sp := V.speed_pos
  have zn : (1:ℝ) ≤ z.natAbs := by exact_mod_cast (show 1 ≤ z.natAbs by omega)
  have U : 1 ≤ z.natAbs*(1+k)*x :=
    one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le zn (by linarith)) xp
  linarith [V.speed_lt,mul_le_mul_of_nonneg_left ub kn,mul_le_mul_of_nonneg_left mub kn,
    mul_le_mul_of_nonneg_left lb (show 0 ≤ 2*z.natAbs*V.speed*k*(1+k) by positivity),
    mul_le_mul_of_nonneg_left U (show 0 ≤ V.speed*k by positivity)]

end Tilt
end KiwiLean.S0009
