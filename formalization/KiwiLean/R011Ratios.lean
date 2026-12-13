import KiwiLean.R011Constants

namespace KiwiLean.R011

theorem c_pos (t : ℕ) : 0 < c t := by
  unfold c
  have hp := Nat.choose_pos (show t ≤ 2*t by omega)
  positivity

theorem c_succ (t : ℕ) : c (t+1) = c t * ((2*(t:ℚ)+1)/(2*(t:ℚ)+2)) := by
  have h := congrArg (Nat.cast : ℕ → ℚ) (Nat.succ_mul_centralBinom_succ t)
  push_cast at h
  change (Nat.centralBinom (t+1) : ℚ) / 4^(t+1) =
    (Nat.centralBinom t : ℚ) / 4^t * _
  rw [pow_succ]
  field_simp
  linarith

theorem c_antitone : Antitone c := by
  apply antitone_nat_of_succ_le
  intro t
  rw [c_succ]
  exact mul_le_of_le_one_right (c_pos _).le ((div_le_one (by positivity)).mpr (by linarith))

end KiwiLean.R011
