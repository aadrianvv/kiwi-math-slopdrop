import KiwiLean.R033.PhysicalRightFrequency
/-! The finite reciprocal right read differs from its fixed limiting kernel
by a SINGLE positive factor: it is exactly 1 when n=0 mod 4, rather than a
sum of unrelated error terms. This remains true at w=0. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def reciprocalGap (n:ℕ):ℝ:=(n:ℝ)+4-2*((2*(n/4):ℕ)+2:ℕ)
theorem reciprocalGap_cases {n:ℕ}(hn:Even n):reciprocalGap n=0 ∨ reciprocalGap n=2:=by
  obtain ⟨k,hk⟩:=hn
  have E:n=4*(n/4) ∨ n=4*(n/4)+2:=by omega
  unfold reciprocalGap
  push_cast
  cases E with
  | inl h=>
    left
    have u:(n:ℝ)=4*((n/4:ℕ):ℝ):=by exact_mod_cast h
    linarith only [u]
  | inr h=>
    right
    have u:(n:ℝ)=4*((n/4:ℕ):ℝ)+2:=by exact_mod_cast h
    linarith only [u]

theorem rightWeight_end_factor (w R J y:ℝ):
    rightWeight true w R J y=exp (-(w/R)*(J-2*R))*rightWeight true w R (2*R) y:=by
  simp only [rightWeight,rightSlope,rightOffset,ite_true,←Real.exp_add]
  congr 1;ring

theorem right_even_end_multiplier {n:ℕ}(hn:Even n){w R:ℝ}(w0:0≤w)(R0:0<R):
    0<exp (-(w/R)*reciprocalGap n) ∧ exp (-(w/R)*reciprocalGap n)≤1 ∧
      0≤1-exp (-(w/R)*reciprocalGap n) ∧ 1-exp (-(w/R)*reciprocalGap n)≤2*w/R:=by
  have rp:0≤w/R:=div_nonneg w0 R0.le
  obtain g|g:=reciprocalGap_cases hn
  · rw [g,mul_zero,exp_zero,sub_self];exact ⟨zero_lt_one,le_rfl,le_rfl,div_nonneg (by positivity) R0.le⟩
  · rw [g]
    have h:exp (-(w/R)*2)≤1:=exp_le_one_iff.mpr (by linarith only [rp])
    refine ⟨exp_pos _,h,sub_nonneg.mpr h,?_⟩
    have e:=Real.add_one_le_exp (-(w/R)*2)
    linarith only [e,show 2*w/R=2*(w/R) by ring]
#print axioms reciprocalGap_cases
#print axioms right_even_end_multiplier
end KiwiLean.R033
