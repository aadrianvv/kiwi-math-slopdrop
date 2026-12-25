import KiwiLean.R007.PhysicalCellExcursion
import KiwiLean.R007.PhysicalLogIsometry
import KiwiLean.R007.ReferenceDyadicExhaustion
/-! Bind the normalized continuum interpolation error to its single
genuine white cell exactly in L², including the last cell of [1,m+1].
This identity may then be evaluated at any countable collection of
queries on one common full-measure event. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4a.Isonormal KiwiLean.R007.BlockApprox KiwiLean.R007.BlockFourier

def rawPhysical (m:ℕ)(u:ℝ):Driving:=sqrt u • physicalLoad (log ((m:ℝ)+1)) (log u)

theorem rawPhysical_ae (m:ℕ){u:ℝ}(up:0<u):⇑(rawPhysical m u)=ᵐ[volume]
  fun x=>(1/sqrt 2)*((Ioc (1:ℝ) ((m:ℝ)+1)).indicator (kernelCut u) x):=by
  filter_upwards [Lp.coeFn_smul (sqrt u) (physicalLoad (log ((m:ℝ)+1)) (log u)),
     physicalLoad_ae (log ((m:ℝ)+1)) (log u)] with x a z
  change (sqrt u • physicalLoad (log ((m:ℝ)+1)) (log u):Driving) x=_
  rw [a,Pi.smul_apply,smul_eq_mul,z,physicalFun,exp_log (show 0<(m:ℝ)+1 by positivity)]
  by_cases W:x∈Ioc (1:ℝ) ((m:ℝ)+1)
  · rw [indicator_of_mem W,indicator_of_mem W,physical_weight,exp_log up,sqrt_mul (by norm_num : (0:ℝ)≤2)]
    unfold kernelCut;field_simp [(sqrt_pos.mpr up).ne',(sqrt_pos.mpr (by norm_num : (0:ℝ)<2)).ne']
  · rw [indicator_of_notMem W,indicator_of_notMem W,mul_zero,mul_zero]

theorem raw_single_cell_identity {k m:ℕ}(kp:0<k)(km:k≤m){u:ℝ}(ui:u∈Icc (k:ℝ) ((k:ℝ)+1)):
    rawPhysical m u-((((k:ℝ)+1-u) • rawPhysical m k)+((u-k) • rawPhysical m ((k:ℝ)+1)))=
        (1/sqrt 2) • defectLoad k kp u:=by
  have K:0<(k:ℝ):=by exact_mod_cast kp
  let a:=(k:ℝ)+1-u;let b:=u-k
  have sub:physicalCell k⊆Ioc (1:ℝ) ((m:ℝ)+1):=by
    rintro y ⟨l,r⟩
    exact ⟨(show (1:ℝ)≤k by exact_mod_cast kp).trans_lt l,
      r.trans (add_le_add_right (by exact_mod_cast km : (k:ℝ)≤m) 1)⟩
  apply Lp.ext
  filter_upwards [Lp.coeFn_sub (rawPhysical m u) (a • rawPhysical m k+b • rawPhysical m ((k:ℝ)+1)),
    Lp.coeFn_add (a • rawPhysical m k) (b • rawPhysical m ((k:ℝ)+1)),
    Lp.coeFn_smul a (rawPhysical m k),Lp.coeFn_smul b (rawPhysical m ((k:ℝ)+1)),
    rawPhysical_ae m (K.trans_le ui.1),rawPhysical_ae m K,rawPhysical_ae m (by positivity:0<(k:ℝ)+1),
    Lp.coeFn_smul (1/sqrt 2) (defectLoad k kp u),(rawDefect_mem k kp u).coeFn_toLp] with y H A B C D E F G V
  change (rawPhysical m u-(a • rawPhysical m k+b • rawPhysical m ((k:ℝ)+1))) y=_
  rw [H,Pi.sub_apply,A,Pi.add_apply,B,C,Pi.smul_apply,Pi.smul_apply,smul_eq_mul,smul_eq_mul,D,E,F,G,
    Pi.smul_apply,smul_eq_mul]
  change _=(1/sqrt 2)*(rawDefect_mem k kp u).toLp _ y
  rw [V];unfold rawDefect
  by_cases win:y∈Ioc (1:ℝ) ((m:ℝ)+1)
  · simp only [indicator_of_mem win]
    by_cases cell:y∈physicalCell k
    · rw [indicator_of_mem cell];dsimp only [a,b,cellDefect];ring
    · rw [indicator_of_notMem cell,mul_zero]
      have h:=cell_defect_compact K ui (zero_lt_one.trans win.1)
      rw [indicator_of_notMem (show y∉Ioc (k:ℝ) ((k:ℝ)+1) from cell)] at h
      have zero:=le_antisymm h.2 h.1
      unfold cellDefect at zero
      dsimp only [a,b];linear_combination (1/sqrt 2)*zero
  · have no:y∉physicalCell k:=fun z=>win (sub z)
    simp only [indicator_of_notMem win,indicator_of_notMem no,mul_zero,add_zero,sub_zero]

theorem seam_price_weight {T y η:ℝ}(hy:1≤y)(ne:0≤η)(he:η≤1/2):
    1≤sqrt y*exp (-η*endDepth T (log y)):=by
  have yp:=zero_lt_one.trans_le hy
  have ly:=log_nonneg hy
  have d:endDepth T (log y)≤log y:=min_le_left ..
  have H:η*endDepth T (log y)≤log y/2:=
    (mul_le_mul_of_nonneg_left d ne).trans ((mul_le_mul_of_nonneg_right he ly).trans_eq (by ring))
  have s:sqrt y=exp (log y/2):=by
    rw [sqrt_eq_rpow,Real.rpow_def_of_pos yp];congr 1;ring
  rw [s,←exp_add,←exp_zero]
  exact exp_le_exp.mpr (by linarith)
#print axioms raw_single_cell_identity
#print axioms seam_price_weight
end KiwiLean.R007.Gaussian

