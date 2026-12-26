import KiwiLean.R033.PrimitiveProfile
/-! Genuine one-sided decay after cutting a Kac window in physical frequency.
The older noise costs exp(-distance/2) at the high-scale side; the newer
noise costs exp(-2 distance) at the low-scale side. Never reflect the kernel. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset

def cutHeight {ι:Type*}(I:Finset ι)(u h:ι→ℝ)(s:ℝ):ℝ:=
  ∑i∈I,h i*exp (-|u i-s|/2)
def splitRead {ι:Type*}(I:Finset ι)(u:ι→ℝ)(f:ι→ℝ→ℝ)(s:ℝ)(high:Bool)(t:ℝ):ℝ:=
  ∑i∈I,if decide (s≤u i)=high then f i t else 0
theorem split_read_eq {ι:Type*}(I:Finset ι)(u:ι→ℝ)(f:ι→ℝ→ℝ)(s t:ℝ):
    splitRead I u f s false t + splitRead I u f s true t = ∑i∈I,f i t:=by
  unfold splitRead;rw [←sum_add_distrib]
  exact sum_congr rfl (fun i _=>by by_cases H:s≤u i <;>simp [H])
theorem cutHeight_nonneg {ι:Type*}(I:Finset ι)(u h:ι→ℝ)(s:ℝ)(hp:∀i∈I,0≤h i):0≤cutHeight I u h s:=
  sum_nonneg (fun i hi=>mul_nonneg (hp i hi) (exp_pos _).le)

theorem low_block_cross {u s t:ℝ}(us:u≤s)(st:s≤t):
    blockProfile u t = exp (-|u-s|/2)*exp (-(t-s)/2):=by
  rw [blockProfile,ite_eq_left (us.trans st),abs_of_nonpos (sub_nonpos.mpr us),←exp_add];congr 1;ring

theorem high_block_cross {u s t:ℝ}(su:s≤u)(_ts:t≤s):
    blockProfile u t ≤ exp (-|u-s|/2)*exp (-2*(s-t)):=by
  rw [blockProfile,abs_of_nonneg (sub_nonneg.mpr su),←exp_add]
  split <;>rename_i w <;>apply exp_le_exp.mpr <;>linarith only [su,w]

theorem cut_low_decay {ι:Type*}(I:Finset ι)(u h:ι→ℝ)(f:ι→ℝ→ℝ)
    (hp:∀i∈I,0≤h i)(price:∀i∈I,∀t,|f i t|≤h i*blockProfile (u i) t)(s t:ℝ)(st:s≤t):
    |splitRead I u f s false t|≤cutHeight I u h s*exp (-(t-s)/2):=by
  unfold splitRead cutHeight
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply sum_le_sum;intro i hi
  by_cases su:s≤u i
  · simp only [su,decide_true,Bool.true_eq_false,ite_false,abs_zero]
    exact mul_nonneg (mul_nonneg (hp i hi) (exp_pos _).le) (exp_pos _).le
  · simp only [su,decide_false,ite_true]
    exact (price i hi t).trans_eq (by rw [low_block_cross (le_of_not_ge su) st,mul_assoc])

theorem cut_high_decay {ι:Type*}(I:Finset ι)(u h:ι→ℝ)(f:ι→ℝ→ℝ)
    (hp:∀i∈I,0≤h i)(price:∀i∈I,∀t,|f i t|≤h i*blockProfile (u i) t)(s t:ℝ)(ts:t≤s):
    |splitRead I u f s true t|≤cutHeight I u h s*exp (-2*(s-t)):=by
  unfold splitRead cutHeight
  apply (Finset.abs_sum_le_sum_abs ..).trans
  rw [Finset.sum_mul]
  apply sum_le_sum;intro i hi
  by_cases su:s≤u i
  · simp only [su,decide_true,ite_true]
    exact (price i hi t).trans ((mul_le_mul_of_nonneg_left (high_block_cross su ts) (hp i hi)).trans_eq (mul_assoc ..).symm)
  · simp only [su,decide_false,Bool.false_eq_true,ite_false,abs_zero]
    exact mul_nonneg (mul_nonneg (hp i hi) (exp_pos _).le) (exp_pos _).le
#print axioms cut_low_decay
#print axioms cut_high_decay
end KiwiLean.R033
