import KiwiLean.R007.PositiveScale
/-! Matching left flank bound about the exact discrete mode. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007
theorem left_step (q:Tilt)(d j:ℕ)(h:d+j<sideMode q):
    sideWeight q d ≤ sideWeight q (d+1)*(q:ℝ)^(2*j) := by
  have R:1≤(q:ℝ)^(2*j)*sideRatio q d := (before_mode q h).le.trans (ratios_decay q d j)
  rw [sideWeight_succ]
  calc sideWeight q d=sideWeight q d*1 := by rw [mul_one]
       _ ≤ sideWeight q d*((q:ℝ)^(2*j)*sideRatio q d) := mul_le_mul_of_nonneg_left R (sideWeight_pos q _).le
       _ = _ := by ring
theorem lower_side_envelope (q:Tilt)(j:ℕ)(jm:j≤sideMode q):
    sideWeight q (sideMode q-j)≤sideWeight q (sideMode q)*(q:ℝ)^(j*(j-1)) := by
  induction j with
  | zero=>simp
  | succ j ih=>
    let d:=sideMode q-(j+1)
    have E:d+1=sideMode q-j:=by dsimp [d]; omega
    have dj:d+j<sideMode q:=by dsimp [d]; omega
    have H:=left_step q d j dj
    rw [E] at H
    change sideWeight q d≤_
    calc _ ≤ sideWeight q (sideMode q-j)*(q:ℝ)^(2*j) := H
         _ ≤ (sideWeight q (sideMode q)*(q:ℝ)^(j*(j-1)))*(q:ℝ)^(2*j) :=
             mul_le_mul_of_nonneg_right (ih (by omega)) (pow_nonneg q.property.1.le _)
         _ = _ := by
           rw [mul_assoc,←pow_add]
           have e:j*(j-1)+2*j=(j+1)*(j+1-1) := by cases j <;> simp; ring
           rw [e]
#print axioms lower_side_envelope
end KiwiLean.R007