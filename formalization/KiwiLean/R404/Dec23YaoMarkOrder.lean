import KiwiLean.R404.Dec23YaoRadialMarks
/-! Angular order of the explicit six Cartesian boundary marks. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Yao
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Clock
open scoped ENNReal Classical Topology

def theta (i : Fin 6) : ℝ := (i.val:ℝ)*Real.pi/3

theorem neighbor_direction_exp (i : Fin 6) : center (neighbor i) = Complex.exp (Complex.I * (theta i : ℂ)) := by
  have base : center (neighbor (1:Fin 6)) = Complex.exp (((Real.pi/3:ℝ):ℂ) * Complex.I) := by
    apply Complex.ext
    · rw [Complex.exp_ofReal_mul_I_re,Real.cos_pi_div_three,center_re]
      norm_num [neighbor]
    · rw [Complex.exp_ofReal_mul_I_im,Real.sin_pi_div_three,center_im]
      norm_num [neighbor]
  have t2 : Real.sqrt 3 ^ 2 = (3:ℝ) := Real.sq_sqrt (by norm_num)
  have t3 : Real.sqrt 3 ^ 3 = 3*Real.sqrt 3 := by rw [pow_succ,t2]
  have t4 : Real.sqrt 3 ^ 4 = (9:ℝ) := by rw [show (4:ℕ)=2*2 by norm_num,pow_mul,t2];norm_num
  have t5 : Real.sqrt 3 ^ 5 = 9*Real.sqrt 3 := by rw [pow_succ,t4]
  have power : ∀ i:Fin 6, center (neighbor i) = center (neighbor (1:Fin 6)) ^ i.val := by
    intro j
    fin_cases j <;> apply Complex.ext <;> norm_num [center_re,center_im,neighbor,pow_succ,Complex.mul_re,Complex.mul_im] <;>
      ring_nf <;> nlinarith only [t2,t3,t4,t5]
  rw [power,base,←Complex.exp_nat_mul]
  congr 1
  unfold theta
  push_cast
  ring

theorem theta_strict : StrictMono theta := by
  intro i j h
  unfold theta
  have H : (i.val:ℝ) < j.val := by exact_mod_cast h
  exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right H Real.pi_pos) (by norm_num)

theorem theta_range (i : Fin 6) : 0 ≤ theta i ∧ theta i < 2*Real.pi := by
  constructor
  · unfold theta;positivity
  · have H : (i.val:ℝ)<6 := by exact_mod_cast i.isLt
    unfold theta
    apply (div_lt_iff₀ (by norm_num:0<(3:ℝ))).mpr
    nlinarith only [mul_lt_mul_of_pos_right H Real.pi_pos]

theorem mark_angle (i : Fin 6) : ∃ r : ℝ, 0<r ∧ radialMark i = (r:ℂ)*Complex.exp (Complex.I * (theta i : ℂ)) := by
  refine ⟨(square (center (neighbor i)))⁻¹, inv_pos.mpr (lt_of_lt_of_le (by norm_num) (neighbor_square_lower i)),?_⟩
  rw [radialMark,neighbor_direction_exp]
  rfl

#print axioms neighbor_direction_exp
#print axioms mark_angle
end KiwiLean.R404.Triangular.Yao
