import KiwiLean.R007.ModeAreaSpacing
import KiwiLean.R007.PrescribedMode
import KiwiLean.R007.FullBoltzmannLocal
/-! Identifies the true geometric wing mean and standard deviation at
the selected tilt with the elementary modal-area formula. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped Topology

def modalSuccess (N:ℕ) (h:0<N) (i:Fin (2*N)):unitInterval:=
  geomSuccess (modeTilt (2*N) (by omega)) i.val
def modalVar (N:ℕ) (h:0<N):ℝ:=rowVariance (modalSuccess N h) (scaleWeights N 1)
def modalStd (N:ℕ) (h:0<N):ℝ:=terminalSd N 1 (modalSuccess N h)
def modalH (N:ℕ) (i:Fin (2*N)):ℝ:=Real.log 2*((i.val:ℝ)+1)/(2*(N:ℝ))

theorem modalH_bounds (N:ℕ) (h:0<N) (i:Fin (2*N)):
    0<modalH N i ∧ modalH N i≤Real.log 2 := by
  have H:0<(N:ℝ):=by exact_mod_cast h
  have L:0<Real.log 2:=Real.log_pos (by norm_num)
  have I:(i.val:ℝ)+1≤2*(N:ℝ):=by exact_mod_cast (show i.val+1≤2*N by omega)
  unfold modalH
  exact ⟨by positivity, (div_le_iff₀ (by positivity)).mpr (mul_le_mul_of_nonneg_left I L.le)⟩

theorem modal_success_value (N:ℕ) (h:0<N) (i:Fin (2*N)):
    (modalSuccess N h i:ℝ)=1-exp (-modalH N i) := by
  change 1-(expTilt _ _:ℝ)^(i.val+1)=_
  rw [expTilt_pow]
  congr 2
  unfold modeScale modalH
  push_cast
  field_simp [(Real.log_pos (by norm_num:1<(2:ℝ))).ne',show (N:ℝ)≠0 by exact_mod_cast h.ne']

theorem modal_mean_sum (N:ℕ) (h:0<N) :
    modalArea (2*N) = ((2*N:ℕ):ℝ)^2+2*chargeMean 1 (modalSuccess N h) := by
  unfold modalArea chargeMean
  congr 2
  apply sum_congr rfl
  intro i _
  unfold modalTerm geoMean
  rw [modal_success_value,sub_sub_cancel,Real.exp_neg]
  have E:exp (modalH N i)≠0:=(exp_pos _).ne'
  have F:exp (modalH N i)≠1:=ne_of_gt (one_lt_exp_iff.mpr (modalH_bounds N h i).1)
  have Z:1-(exp (modalH N i))⁻¹ ≠0:=by
    intro p;apply F;field_simp [E] at p;linarith
  push_cast
  change ((i.val:ℝ)+1)/(exp (modalH N i)-1)=_
  field_simp [E,Z,sub_ne_zero.mpr F]
  ring

theorem modal_coefficient_window (N:ℕ) (h:0<N) (i:Fin (2*N)):
    (1/2:ℝ)≤1-(modalSuccess N h i:ℝ) ∧
    2/Real.log 2 ≤ scaleWeights N 1 i/(modalSuccess N h i:ℝ) ∧
    scaleWeights N 1 i/(modalSuccess N h i:ℝ) ≤ 4/Real.log 2 := by
  have H:=modalH_bounds N h i
  have L:0<Real.log 2:=Real.log_pos (by norm_num)
  have Q:=weight_to_success_bounds (modalH N i) H.1 H.2
  have P:(expSuccess (modalH N i) H.1:ℝ)=(modalSuccess N h i:ℝ):= (modal_success_value N h i).symm
  rw [P,Real.exp_log (by norm_num)] at Q
  have E: scaleWeights N 1 i = (2/Real.log 2)*modalH N i := by
    unfold scaleWeights modalH
    push_cast;field_simp [L.ne'];ring
  refine ⟨?_,?_,?_⟩
  · rw [modal_success_value,sub_sub_cancel]
    calc (1/2:ℝ)=exp (-(Real.log 2)):=by rw [Real.exp_neg,Real.exp_log (by norm_num)];norm_num
         _≤_:=Real.exp_le_exp.mpr (neg_le_neg H.2)
  · rw [E,mul_div_assoc];exact le_mul_of_one_le_right (by positivity) Q.1
  · rw [E,mul_div_assoc]
    simpa only [show (4:ℝ)/Real.log 2=(2/Real.log 2)*2 by ring] using
      mul_le_mul_of_nonneg_left Q.2 (by positivity : 0≤2/Real.log 2)

theorem modal_variance_scale (N:ℕ) (h:0<N):
    (2*(N:ℝ))*((2/Real.log 2)^2*(1/2))≤modalVar N h ∧
    modalVar N h≤2*(N:ℝ)*(4/Real.log 2)^2 := by
  have Q:=ratio_variance_bounds (modalSuccess N h) (scaleWeights N 1) (by positivity : 0≤2/Real.log 2) (by norm_num : (0:ℝ)≤1/2)
    (fun i=>(modal_coefficient_window N h i).1) (fun i=>(modal_coefficient_window N h i).2.1)
    (fun i=>(modal_coefficient_window N h i).2.2)
  simpa only [modalVar,Nat.cast_mul,Nat.cast_ofNat] using Q

#print axioms modal_mean_sum
#print axioms modal_variance_scale
end KiwiLean.R007.Switch
