import KiwiLean.R406.VorosUpper
import KiwiLean.R406.VorosGrowth

/-! Quantization brackets the phase at any radius between two consecutive target values. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Metric Real
open scoped Topology ComplexConjugate

namespace Voros


open Scaling

variable {E : ℕ → ℝ} (s : Solution (arc (2*α)) (π/5) E)
include s


theorem radius_indices (t : ℝ) (tp : 0 < t) :
    ∃ m n : ℕ, (∀ i < m, E i < t) ∧ (∀ j, t < E (j+n)) ∧
      -4*π/5 < (m:ℝ)*π - total (2*α) E t ∧
      (n:ℝ)*π - total (2*α) E t < 4*π/5 := by
  obtain ⟨i,H⟩ := cutoff s.sum t
  have B : t < E i := by
    have D := H 0
    rw [zero_add,←div_eq_mul_inv] at D
    exact (div_lt_one (s.pos i)).mp (by linarith)
  have f : ∃ i, t ≤ E i := ⟨_,B.le⟩
  have g : ∃ i, t < E i := ⟨_,B⟩
  let m := Nat.find f
  let n := Nat.find g
  have U (i) : total (2*α) E (E i) = ((i:ℝ)+1/2)*π + π/5 := (s.eqn i).tsum_eq
  have inc := (Solution.total_strict s sin_double).monotone
  refine ⟨m,n,fun j h => lt_of_not_ge (Nat.find_min f h),
    fun j => (Nat.find_spec g).trans_le (s.mono.monotone (Nat.le_add_left _ _)),?_,?_⟩
  · have L := inc (show t ≤ E m from Nat.find_spec f)
    rw [U] at L
    linarith [pi_pos]
  obtain hn|a := Nat.eq_zero_or_pos n
  · have R : total (2*α) E t ≥ 0 := by
      exact (show total (2*α) E 0 = 0 by simp [total,arc_zero]).symm.trans_le (inc (by positivity))
    rw [hn,Nat.cast_zero]
    linarith [pi_pos]
  have K : n-1 < Nat.find g := Nat.sub_lt a (by decide)
  have L := inc (le_of_not_gt (Nat.find_min g K))
  rw [U,Nat.cast_sub (by omega : 1 ≤ n),Nat.cast_one] at L
  linarith [pi_pos]

end Voros
end KiwiLean.R406
