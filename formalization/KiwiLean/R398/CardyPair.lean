import KiwiLean.R398.CardyStep

/-!
# The two auxiliary triples are quantitatively independent

At the first triple the quadratic coefficient ratio vanishes. At the
second it is positive, since cot(2π/3) lies strictly between −1 and 0.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Cardy

open KiwiLean.R404.Triangular Set Filter MeasureTheory Real Metric
open scoped Topology
noncomputable section

def regular : Triple := ![π/2,π,3*π/2]
def skew : Triple := ![π/2,π,4*π/3]

theorem B_regular : B regular = 1 := by
  change cot (π/2/2) = 1
  rw [show π/2/2 = π/4 by ring,cot_eq_cos_div_sin,sin_pi_div_four,cos_pi_div_four]
  exact div_self (by positivity)

theorem C_regular : C regular = 0 := by
  change cot (π/2) = 0
  rw [cot_eq_cos_div_sin,cos_pi_div_two,zero_div]

theorem D_regular : D regular = -1 := by
  change cot (3*π/2/2) = -1
  rw [show 3*π/2/2 = π-π/4 by ring,cot_eq_cos_div_sin,sin_pi_sub,cos_pi_sub,
    sin_pi_div_four,cos_pi_div_four,neg_div,div_self (by positivity)]

theorem B_skew : B skew = 1 := B_regular
theorem C_skew : C skew = 0 := C_regular

theorem D_skew : -1 < D skew ∧ D skew < 0 := by
  change -1 < cot (4*π/3/2) ∧ cot (4*π/3/2) < 0
  rw [show 4*π/3/2 = π-π/3 by ring,cot_eq_cos_div_sin,sin_pi_sub,cos_pi_sub,
    sin_pi_div_three,cos_pi_div_three]
  have h : 1 < √3 := by
    nlinarith [sqrt_nonneg 3,sq_sqrt (by norm_num : (0:ℝ) ≤ 3)]
  rw [lt_div_iff₀ (by positivity),div_lt_iff₀ (by positivity)]
  constructor <;> linarith

theorem regular_mem : regular ∈ chart := by
  refine ⟨?_,by rw [D_regular,C_regular];norm_num,by rw [C_regular,B_regular];norm_num⟩
  intro i
  fin_cases i <;> simp [regular] <;> constructor <;> linarith [pi_pos]

theorem skew_mem : skew ∈ chart := by
  refine ⟨?_,by rw [C_skew];exact D_skew.2,by rw [C_skew,B_skew];norm_num⟩
  intro i
  fin_cases i <;> simp [skew] <;> constructor <;> linarith [pi_pos]

theorem k_regular : k regular = 0 := by rw [k,B_regular,C_regular,D_regular];norm_num
theorem k_skew : 0 < k skew := by rw [k,B_skew,C_skew];linarith [D_skew.1]

def separation := min 1 (k skew / 4)

theorem separation_pos : 0 < separation := by
  have p := k_skew
  unfold separation
  positivity

theorem separation_le : separation ≤ 1 := min_le_left _ _
theorem separation_gap : 4*separation ≤ k skew := by
  unfold separation
  linarith [min_le_right (1:ℝ) (k skew / 4)]

theorem independent {x y : Triple} (reg : |k x-k regular| ≤ separation)
    (sk : |k y-k skew| ≤ separation) :
    |k x| ≤ 1 ∧ separation ≤ k y - k x := by
  rw [k_regular,sub_zero] at reg
  exact ⟨reg.trans separation_le,by
    linarith [(abs_le.mp reg).2,(abs_le.mp sk).1,separation_pos,separation_gap]⟩

end
end KiwiLean.R398.Arm.Transform.Stop.Cardy
