module

public import KiwiLean.P16a.TiltedCoverBasic

/-! The depth and the label budget for tilted thinning. -/
@[expose] public section
namespace KiwiLean.P16a.Tilted
open Filter Real

noncomputable def depth (d : ℝ) : ℕ := ⌈1000*d⌉₊

noncomputable def target (d : ℝ) : ℕ := 100*(depth d+1)*(10*reserve d+1)

private lemma exp_large : 2*100*1002*(10:ℝ)^12 ≤ exp 1000 := by
  have h : (100:ℝ) ≤ exp 100 := by linarith only [add_one_le_exp 100]
  refine le_trans (by norm_num : 2*100*1002*(10:ℝ)^12 ≤ 100^10)
    ((pow_le_pow_left₀ (by norm_num) h 10).trans_eq ?_)
  rw [← exp_nat_mul]
  norm_num

/-- The factor d in the depth cancels the 1/d in the reservoir size. -/
theorem target_bounds {d : ℝ} (hd : 1 ≤ d) :
    2*(target d:ℝ) ≤ exp (d+11000) ∧
    2*(target d:ℝ) ≤ exp 11000 * exp d ∧
    10*(depth d+1) ≤ 10*reserve d+1 := by
  have hp := zero_lt_one.trans_le hd
  have he : d ≤ exp (d+10000) := by linarith only [add_one_le_exp (d+10000)]
  have he' : d^2 ≤ 4*exp (d+10000) := by
    have h : d/2 ≤ exp ((d+10000)/2) := by
      linarith only [add_one_le_exp ((d+10000)/2)]
    have hh := pow_le_pow_left₀ (by positivity) h 2
    rw [sq (exp _),← exp_add,add_halves] at hh
    linarith only [hh]
  have hu : (depth d:ℝ) + 1 ≤ 1002*d := by
    unfold depth
    linarith only [hd,Nat.ceil_lt_add_one (by positivity : 0 ≤ 1000*d)]
  have hv : 10*(reserve d:ℝ) + 1 ≤ 10^12*exp (d+10000)/d := by
    have h : (reserve d:ℝ) < 10^10*exp (d+10000)/d + 1 :=
      Nat.ceil_lt_add_one (by positivity)
    rw [← sub_lt_iff_lt_add,lt_div_iff₀ hp] at h
    rw [le_div_iff₀ hp]
    linarith only [h,he,exp_pos (d+10000)]
  have hbig : 2*(target d:ℝ) ≤ exp (d+11000) := by
    unfold target
    push_cast
    calc
      _ ≤ 2*(100*(1002*d)*(10^12*exp (d+10000)/d)) := by gcongr
      _ = 2*100*1002*10^12 * exp (d+10000) := by field_simp
      _ ≤ exp 1000 * exp (d+10000) := mul_le_mul_of_nonneg_right exp_large (exp_pos _).le
      _ = _ := by rw [← exp_add]; congr 1; ring
  refine ⟨hbig,by rw [← exp_add,add_comm]; exact hbig,?_⟩
  have hlow : 10^10*exp (d+10000)/d ≤ (reserve d:ℝ) := Nat.le_ceil _
  have hlt : (depth d:ℝ)+1 ≤ reserve d := by
    refine hu.trans (le_trans ?_ hlow)
    rw [le_div_iff₀ hp]
    linarith only [he',exp_pos (d+10000)]
  have : depth d+1 ≤ reserve d := by exact_mod_cast hlt
  omega

end KiwiLean.P16a.Tilted
