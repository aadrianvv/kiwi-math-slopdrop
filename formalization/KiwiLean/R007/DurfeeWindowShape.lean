import KiwiLean.R007.PrescribedMode
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
/-! Ratio-normalized local Gaussian shape of the actual untruncated
Durfee-side weights. The local Taylor estimate is for the true weight
ratio, with a telescoped error uniform over an entire finite window. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open Real Filter
open scoped Topology

def shape (x:ℝ):ℝ:=log (exp x-1)
def b:ℝ:=log 2

def score (M:ℝ) (d:ℕ):ℝ:=-2*((d:ℝ)-M*b)^2/M-(d:ℝ)/M

theorem shape_at_center:shape b=0:=by
  rw [shape,show exp b=2 by exact Real.exp_log (by norm_num),show (2:ℝ)-1=1 by norm_num,Real.log_one]

theorem shape_derivative:HasDerivAt shape 2 b:=by
  have E:exp b=2:=Real.exp_log (by norm_num)
  have D:=((Real.hasDerivAt_exp b).sub_const 1).log (by simp only [E];norm_num)
  change HasDerivAt (fun x:ℝ=>log (exp x-1)) 2 b
  simpa only [E,show (2:ℝ)-1=1 by norm_num,div_one] using D

theorem shape_linear {e:ℝ} (he:0<e):
    ∃r:ℝ,0<r ∧ ∀x:ℝ,|x-b|<r → |shape x-2*(x-b)|≤e*|x-b| := by
  obtain ⟨r,hr,H⟩:=Metric.eventually_nhds_iff.mp (shape_derivative.isLittleO.bound he)
  refine ⟨r,hr,fun x hx=>?_⟩
  have K:=H (show dist x b<r by simpa only [Real.dist_eq] using hx)
  simpa only [Real.norm_eq_abs,shape_at_center,sub_zero,smul_eq_mul,mul_comm (x-b) 2] using K

theorem log_ratio (M:ℝ) (p:0<M) (d:ℕ):
    log (sideRatio (expTilt M p) d)=1/M-2*shape (((d:ℝ)+1)/M) := by
  let x:=((d:ℝ)+1)/M
  have X:0<x:=div_pos (by positivity) p
  have e0:exp x≠0:=(Real.exp_pos _).ne'
  have en:exp x-1≠0:=(sub_pos.mpr (Real.one_lt_exp_iff.mpr X)).ne'
  have A:exp (-((2*d+1:ℕ):ℝ)/M)=exp (1/M)/(exp x)^2:=by
    rw [←Real.exp_nat_mul,←Real.exp_sub]
    congr 1;dsimp [x];push_cast;ring
  have B:1-exp (-x)=(exp x-1)/exp x:=by rw [Real.exp_neg];field_simp
  have C:sideRatio (expTilt M p) d=exp (1/M)/(exp x-1)^2:=by
    rw [sideRatio,expTilt_pow,expTilt_pow,A]
    simp only [Nat.cast_add,Nat.cast_one]
    rw [show -((d:ℝ)+1)/M= -x by dsimp [x];ring,B]
    field_simp [e0,en]
  rw [C,Real.log_div (Real.exp_pos _).ne' (pow_ne_zero _ en), Real.log_exp,Real.log_pow]
  rfl

theorem score_step (M:ℝ) (p:0<M) (d:ℕ):
    score M (d+1)-score M d=1/M-4*(((d:ℝ)+1)/M-b) := by
  unfold score;push_cast;field_simp [p.ne'];ring

theorem local_step (M:ℝ) (p:0<M) (d:ℕ) {B:ℝ}
    (h:|shape (((d:ℝ)+1)/M)-2*(((d:ℝ)+1)/M-b)|≤B):
    |(log (sideWeight (expTilt M p) (d+1))-score M (d+1))-
      (log (sideWeight (expTilt M p) d)-score M d)|≤2*B := by
  rw [sideWeight_succ,Real.log_mul (sideWeight_pos _ _).ne' (sideRatio_pos _ _).ne',log_ratio]
  have s:=score_step M p d
  have E:(log (sideWeight (expTilt M p) d)+(1/M-2*shape (((d:ℝ)+1)/M))-score M (d+1))-
      (log (sideWeight (expTilt M p) d)-score M d)=
      -2*(shape (((d:ℝ)+1)/M)-2*(((d:ℝ)+1)/M-b)):=by linarith only [s]
  rw [E,abs_mul,show |(-2:ℝ)|=2 by norm_num]
  exact mul_le_mul_of_nonneg_left h (by norm_num)

theorem walk_bound (g:ℕ→ℝ) (a K:ℕ) (B:ℝ)
    (h:∀j<K,|g (a+j+1)-g (a+j)|≤B):
    |g (a+K)-g a|≤(K:ℝ)*B := by
  induction K with
  | zero=>simp
  | succ k ih=>
    have H:=h k (Nat.lt_succ_self _)
    have I:=ih (fun j hj=>h j (Nat.lt_succ_of_lt hj))
    rw [show a+(k+1)=a+k+1 by omega,show g (a+k+1)-g a=
      (g (a+k+1)-g (a+k))+(g (a+k)-g a) by ring]
    exact (abs_add_le _ _).trans ((add_le_add H I).trans_eq (by push_cast;ring))

theorem log_weight_window (M:ℝ) (p:0<M) (a K:ℕ) {e L r:ℝ} (e0:0≤e)
    (bound:∀x:ℝ,|x-b|<r → |shape x-2*(x-b)|≤e*|x-b|)
    (range:∀j<K,|((a+j:ℕ)+1:ℝ)/M-b|≤L) (small:L<r):
    |(log (sideWeight (expTilt M p) (a+K))-log (sideWeight (expTilt M p) a))-
      (score M (a+K)-score M a)|≤(K:ℝ)*(2*e*L) := by
  let g:=fun d=>log (sideWeight (expTilt M p) d)-score M d
  have H:=walk_bound g a K (2*(e*L)) (fun j hj=>local_step M p (a+j)
    ((bound _ ((range j hj).trans_lt small)).trans (mul_le_mul_of_nonneg_left (range j hj) e0)))
  dsimp only [g] at H
  convert H using 1 <;> congr 1 <;> ring
#print axioms log_ratio
#print axioms log_weight_window
end KiwiLean.R007.SideCLT
