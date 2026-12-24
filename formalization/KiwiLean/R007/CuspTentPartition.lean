import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Tactic
/-! Neighboring peak-normalized cusp tents give an approximate partition
of unity, with an explicit mesh-uniform normalization defect. This is a
deterministic interpolation fact; it asserts no probabilistic limit. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Real

def hatRatio (h u:ℝ):ℝ:=sinh (u/2)/sinh (h/2)

theorem hat_partition_identity {h:ℝ} (hh:0<h) (r:ℝ) :
    hatRatio h (h-r)+hatRatio h r = cosh ((2*r-h)/4)/cosh (h/4) := by
  let a:=h/4
  let b:=(2*r-h)/4
  have ha:0<a:=by dsimp [a];linarith
  have hs:0<sinh a:=sinh_pos_iff.mpr ha
  have hc:0<cosh a:=(by norm_num : (0:ℝ)<1).trans_le (one_le_cosh a)
  change sinh ((h-r)/2)/sinh (h/2)+sinh (r/2)/sinh (h/2)=cosh b/cosh a
  rw [←add_div,show (h-r)/2=a-b by dsimp [a,b];ring,
    show r/2=a+b by dsimp [a,b];ring,show h/2=2*a by dsimp [a];ring,
    sinh_sub,sinh_add,sinh_two_mul]
  field_simp [hs.ne',hc.ne']
  <;> ring

theorem hat_partition_bounds {h r:ℝ} (hh:0<h) (hr:0≤r) (rh:r≤h):
    0≤hatRatio h (h-r) ∧ 0≤hatRatio h r ∧
    1/cosh (h/4)≤hatRatio h (h-r)+hatRatio h r ∧ hatRatio h (h-r)+hatRatio h r≤1 := by
  have pos:0<sinh (h/2):=sinh_pos_iff.mpr (by linarith)
  have hc:0<cosh (h/4):=lt_of_lt_of_le (by norm_num) (one_le_cosh _)
  have H:=hat_partition_identity hh r
  refine ⟨div_nonneg (sinh_nonneg_iff.mpr (by linarith)) pos.le,
    div_nonneg (sinh_nonneg_iff.mpr (by linarith)) pos.le,?_,?_⟩
  · rw [H];exact div_le_div_of_nonneg_right (one_le_cosh _) hc.le
  · rw [H];apply (div_le_one hc).2
    apply cosh_le_cosh.mpr
    rw [abs_of_pos (by linarith : 0<h/4)]
    exact abs_le.mpr ⟨by linarith,by linarith⟩

/-- Two-point interpolation controls all locally continuous loads without
inventing regularity of the underlying white noise. -/
theorem hat_interpolation_error {h r a b f ω M:ℝ} (hh:0<h) (hr:0≤r) (rh:r≤h)
    (hω:0≤ω) (ha:|a-f|≤ω) (hb:|b-f|≤ω) (hM:|f|≤M):
    |hatRatio h (h-r)*a+hatRatio h r*b-f|≤ ω+(1-1/cosh (h/4))*M := by
  let l:=hatRatio h (h-r)
  let q:=hatRatio h r
  obtain ⟨lp,qp,zp,zo⟩:=hat_partition_bounds hh hr rh
  change 0≤l at lp;change 0≤q at qp;change _≤l+q at zp;change l+q≤1 at zo
  have L:|l*(a-f)|≤l*ω:=by rw [abs_mul,abs_of_nonneg lp];exact mul_le_mul_of_nonneg_left ha lp
  have Q:|q*(b-f)|≤q*ω:=by rw [abs_mul,abs_of_nonneg qp];exact mul_le_mul_of_nonneg_left hb qp
  have Z:|(l+q-1)*f|≤(1-1/cosh (h/4))*M:=by
    rw [abs_mul,abs_of_nonpos (by linarith : l+q-1≤0)]
    exact mul_le_mul (by linarith) hM (abs_nonneg _) (by linarith)
  calc
    _ = |(l*(a-f)+q*(b-f))+(l+q-1)*f| := by change |l*a+q*b-f|=_;congr 1;ring
    _ ≤ (|l*(a-f)|+|q*(b-f)|)+|(l+q-1)*f| :=
      (abs_add_le ..).trans (add_le_add_right (abs_add_le ..) _)
    _ ≤ (l*ω+q*ω)+(1-1/cosh (h/4))*M:=add_le_add (add_le_add L Q) Z
    _ ≤ _:=by nlinarith only [mul_nonneg (sub_nonneg.mpr zo) hω]
#print axioms hat_partition_identity
#print axioms hat_partition_bounds
#print axioms hat_interpolation_error
end KiwiLean.R007.Gaussian
