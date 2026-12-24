import KiwiLean.R007.DurfeeWindowShape
import KiwiLean.R007.ModalWingMoments
/-! Response of the true conditional mean area to a moving Durfee side.
At the critical side the derivative per added cell is 4 log 2, not
2 log 2: both wings contribute in addition to the Durfee square. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.SideCLT
open MeasureTheory ProbabilityTheory Filter Real Finset BlockFourier
open scoped Topology

def targetArea (M:ℝ) (d:ℕ):ℝ:=(d:ℝ)^2+2*∑i∈range d,((i:ℝ)+1)/(exp (((i:ℝ)+1)/M)-1)
def marginalSlope (x:ℝ):ℝ:=2*x+2*x/(exp x-1)

theorem slope_center:marginalSlope b=4*b:=by
  unfold marginalSlope
  rw [show exp b=2 by exact Real.exp_log (by norm_num)]
  ring
theorem slope_continuous : ContinuousAt marginalSlope b:=by
  have E:exp b-1≠0:=by rw [show exp b=2 by exact Real.exp_log (by norm_num)];norm_num
  exact ((continuousAt_const.mul continuousAt_id).add ((continuousAt_const.mul continuousAt_id).div
    (Real.continuous_exp.continuousAt.sub continuousAt_const) E))
theorem slope_modulus {e:ℝ} (he:0<e):∃r:ℝ,0<r∧∀x:ℝ,|x-b|<r → |marginalSlope x-4*b|≤e:=by
  obtain ⟨r,rp,H⟩:=Metric.continuousAt_iff.mp slope_continuous e he
  refine ⟨r,rp,fun x hx=>?_⟩
  have K:=H (by simpa only [Real.dist_eq] using hx)
  simpa only [Real.dist_eq,slope_center] using K.le

theorem target_true (M:ℝ) (p:0<M) (d:ℕ):
    targetArea M d = (d:ℝ)^2+2*chargeMean 1 (fun i:Fin d=>geomSuccess (boltzTilt M p) i.val) := by
  unfold targetArea chargeMean
  rw [Fin.sum_univ_eq_sum_range (fun j:ℕ=>(((1:ℕ):ℝ)+(j:ℝ))*geoMean (geomSuccess (boltzTilt M p) j))]
  congr 2;apply sum_congr rfl;intro i _
  rw [boltzmann_success_as_exp M p i]
  let t:=((i:ℝ)+1)/M
  have tp:0<t:=by dsimp [t];positivity
  have e:(exp t)≠0:=(exp_pos _).ne'
  have e1:exp t≠1:=ne_of_gt (one_lt_exp_iff.mpr tp)
  simp only [Nat.cast_one,geoMean,expSuccess]
  change ((i:ℝ)+1)/(exp t-1)=(1+(i:ℝ))*((1-(1-exp (-t)))/(1-exp (-t)))
  rw [sub_sub_cancel,Real.exp_neg]
  have z:1-(exp t)⁻¹≠0:=by intro H;apply e1;field_simp [e] at H;linarith
  push_cast;field_simp [e,e1,sub_ne_zero.mpr e1,z];ring

theorem target_area_step (M:ℝ) (p:0<M) (d:ℕ):
    targetArea M (d+1)-targetArea M d=M*marginalSlope (((d:ℝ)+1)/M)-1 := by
  unfold targetArea marginalSlope;rw [sum_range_succ];push_cast
  field_simp [p.ne']; ring

theorem target_center_window {M e:ℝ} (p:0<M) (a K:ℕ)
    (H:∀j<K,|marginalSlope (((a+j:ℕ)+1:ℝ)/M)-4*b|≤e):
    |targetArea M (a+K)-targetArea M a-(4*b*M)*(K:ℝ)|≤(K:ℝ)*(M*e+1) := by
  let g:=fun i:ℕ=>targetArea M i-(4*b*M)*(i:ℝ)
  have D(j:ℕ)(hj:j<K):|g (a+j+1)-g (a+j)|≤M*e+1:=by
    let x:=((a+j:ℕ)+1:ℝ)/M
    have B:marginalSlope x-4*b≤e:=(abs_le.mp (H j hj)).2
    have A: -e≤marginalSlope x-4*b:=(abs_le.mp (H j hj)).1
    have E:=target_area_step M p (a+j)
    change targetArea M (a+j+1)-targetArea M (a+j)=M*marginalSlope x-1 at E
    apply abs_le.mpr
    dsimp only [g];push_cast
    constructor <;> nlinarith only [E,mul_le_mul_of_nonneg_left A p.le,mul_le_mul_of_nonneg_left B p.le]
  have Z:=walk_bound g a K (M*e+1) D
  convert Z using 1
  dsimp only [g];push_cast;congr 1;ring

#print axioms target_true
#print axioms target_center_window
end KiwiLean.R007.SideCLT
