import KiwiLean.R007.FullWingGaussian
/-! Choose a genuine approximately central integer Durfee side
at the prescribed modal tilt q=exp(-log(2)/d). Adjacent modal areas
are separated by O(d), not by the O(d^(3/2)) wing fluctuation. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open Finset

def modalTerm (d i:ℕ):ℝ:=(i:ℝ)/(Real.exp (Real.log 2*(i:ℝ)/(d:ℝ))-1)
def modalArea (d:ℕ):ℝ:=(d:ℝ)^2+2*∑i:Fin d,modalTerm d (i.val+1)

theorem modalTerm_bounds {d i:ℕ} (hi:0 < i) (hd:i≤d):
    0≤modalTerm d i ∧ modalTerm d i≤(d:ℝ)/Real.log 2 := by
  let h:=Real.log 2
  have P:0<h:=Real.log_pos (by norm_num)
  have I:0<(i:ℝ):=by exact_mod_cast hi
  have D:0<(d:ℝ):=by exact_mod_cast (hi.trans_le hd)
  let t:=h*(i:ℝ)/(d:ℝ)
  have T:0<t:=by dsimp [t];positivity
  have E:t≤Real.exp t-1:=by linarith only [Real.add_one_le_exp t]
  change 0≤(i:ℝ)/(Real.exp t-1) ∧ (i:ℝ)/(Real.exp t-1)≤(d:ℝ)/h
  refine ⟨div_nonneg I.le (T.le.trans E), (div_le_div_of_nonneg_left I.le T E).trans_eq ?_⟩
  dsimp [t];field_simp

theorem modalTerm_top {d:ℕ} (hd:0<d):modalTerm d d=d := by
  have D:(d:ℝ)≠0:=by exact_mod_cast hd.ne'
  unfold modalTerm
  rw [mul_div_cancel_right₀ _ D,Real.exp_log (by norm_num:0<(2:ℝ))]
  norm_num

theorem modalTerm_increment {d i:ℕ} (hi:0 < i) (hd:i≤d):
    modalTerm (d+1) i - modalTerm d i ≤ 2/Real.log 2 := by
  let h:=Real.log 2
  have H:0<h:=Real.log_pos (by norm_num)
  have I:0<(i:ℝ):=by exact_mod_cast hi
  have ID:(i:ℝ)≤d:=by exact_mod_cast hd
  have D:0<(d:ℝ):=I.trans_le ID
  let t:=h*(i:ℝ)/(d:ℝ);let u:=h*(i:ℝ)/((d:ℝ)+1)
  have T:0<t:=by dsimp [t];positivity
  have U:0<u:=by dsimp [u];positivity
  have UT:u≤t:=div_le_div_of_nonneg_left (by positivity) D (by linarith)
  have th:t≤h:=(div_le_iff₀ D).mpr (mul_le_mul_of_nonneg_left ID H.le)
  have cap:Real.exp t≤2:=(Real.exp_le_exp.mpr th).trans_eq (Real.exp_log (by norm_num))
  have Et:t≤Real.exp t-1:=by linarith only [Real.add_one_le_exp t]
  have Eu:u≤Real.exp u-1:=by linarith only [Real.add_one_le_exp u]
  have Et':0<Real.exp t-1:=T.trans_le Et
  have Eu':0<Real.exp u-1:=U.trans_le Eu
  have A:=mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-t)) (Real.exp_pos t).le
  rw [←Real.exp_add,show t+(u-t)=u by ring] at A
  have lip:Real.exp t-Real.exp u≤2*(t-u):=by
    have B:=mul_le_mul_of_nonneg_right cap (sub_nonneg.mpr UT)
    linarith only [A,B]
  change (i:ℝ)/(Real.exp (h*i/((d+1:ℕ):ℝ))-1)-(i:ℝ)/(Real.exp t-1)≤2/h
  rw [Nat.cast_add_one]
  change (i:ℝ)/(Real.exp u-1)-(i:ℝ)/(Real.exp t-1)≤2/h
  calc
    _=(i:ℝ)*(Real.exp t-Real.exp u)/((Real.exp u-1)*(Real.exp t-1)):=by
      field_simp [Eu'.ne',Et'.ne'];ring
    _≤(i:ℝ)*(2*(t-u))/(u*t):=div_le_div₀ (mul_nonneg I.le (mul_nonneg (by norm_num) (sub_nonneg.mpr UT)))
      (mul_le_mul_of_nonneg_left lip I.le) (mul_pos U T) (mul_le_mul Eu Et T.le Eu'.le)
    _=2/h:=by dsimp [t,u];field_simp;ring

theorem modalArea_increment {d:ℕ} :
    modalArea (d+1)-modalArea d ≤
      (d:ℝ)*(4+4/Real.log 2)+3 := by
  have Q:(∑i:Fin d,(modalTerm (d+1) (i.val+1)-modalTerm d (i.val+1)))≤
      ∑_i:Fin d,2/Real.log 2 := sum_le_sum fun i _=>modalTerm_increment (Nat.succ_pos _) i.isLt
  rw [sum_sub_distrib] at Q
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at Q
  unfold modalArea
  rw [Fin.sum_univ_castSucc]
  simp only [Fin.val_castSucc,Fin.val_last,modalTerm_top (Nat.succ_pos d),Nat.cast_add_one]
  simp only [div_eq_mul_inv] at Q ⊢
  nlinarith only [Q]

#print axioms modalArea_increment
end KiwiLean.R007.Switch

