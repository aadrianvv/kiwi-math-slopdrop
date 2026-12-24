import KiwiLean.R404.Dec23LeadingRayInterpolation

/-! Exact regularity of the leading profile, a separate obligation from
any companion fixed-p derivative convergence certificate. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm
open scoped Topology ContDiff

theorem smooth_volume_ray {F:ℝ→ℝ} (s:ℝ)
    (paths:∀x:ℝ,∀(m:ℕ→ℕ)(p:ℕ→Icc (0:ℝ) 1),Tendsto m atTop atTop→
      Tendsto (fun n=>leadingArgument (m n) (p n)) atTop (𝓝 x)→Tendsto (fun n=>leadingAtom (m n) (p n)) atTop (𝓝 (F x)))
    (upper:∀j:ℕ,∀a:ℝ,0<a→UniformLocalUpper |s| j a):ContDiffOn ℝ ∞ (rayVolume F s) (Ioi 0):=by
  intro y yp
  change 0<y at yp
  have ap:0<y/2:=half_pos yp
  have hab:y/2<y+1:=by linarith only [yp]
  have hi:y∈Ioo (y/2) (y+1):=⟨by linarith only [yp],lt_add_one _⟩
  have H:=smooth_grid_value hab ap.le rayM rayC (rayQ s) rayM_pos rayM_grow
    (ray_nodal_bound (b:=y+1) s (fun j=>upper j (y/2) ap)) (rayVolume F s)
    (fun z hz=>ray_pointwise paths s (ap.trans hz.1))
  exact (H.contDiffAt (isOpen_Ioo.mem_nhds hi)).contDiffWithinAt

theorem smooth_leading_from_two_rays {F:ℝ→ℝ}
    (plus:ContDiffOn ℝ ∞ (rayVolume F 1) (Ioi 0))
    (minus:ContDiffOn ℝ ∞ (rayVolume F (-1)) (Ioi 0)) {x:ℝ}(nx:x≠0):ContDiffAt ℝ ∞ F x:=by
  have raise {y:ℝ}(yp:0<y):(y^(91/36:ℝ))^(36/91:ℝ)=y:=by
    rw [←Real.rpow_mul yp.le,show (91/36:ℝ)*(36/91)=1 by norm_num,Real.rpow_one]
  have val (s:ℝ){z:ℝ}(zp:0<z):z^(96/91:ℝ)*rayVolume F s z=F (s*z^(36/91:ℝ)):=by
    rw [rayVolume,←mul_assoc,←Real.rpow_add zp,add_neg_cancel,Real.rpow_zero,one_mul]
  by_cases xp:0<x
  · let v:=fun y:ℝ=>y^(91/36:ℝ)
    have vp:0<v x:=Real.rpow_pos_of_pos xp _
    have sm:ContDiffAt ℝ ∞ v x:=Real.contDiffAt_rpow_const_of_ne nx
    apply ((sm.rpow_const_of_ne (p:=96/91) vp.ne').mul ((plus.contDiffAt (isOpen_Ioi.mem_nhds vp)).comp x sm)).congr_of_eventuallyEq
    filter_upwards [isOpen_Ioi.eventually_mem xp] with y yp
    change F y=(v y)^(96/91:ℝ)*rayVolume F 1 (v y)
    rw [val 1 (Real.rpow_pos_of_pos yp _),one_mul,show (v y)^(36/91:ℝ)=y from raise yp]
  · have xn:x<0:=lt_of_le_of_ne (not_lt.mp xp) nx
    let v:=fun y:ℝ=>(-y)^(91/36:ℝ)
    have vp:0<v x:=Real.rpow_pos_of_pos (neg_pos.mpr xn) _
    have sm:ContDiffAt ℝ ∞ v x:=contDiffAt_id.neg.rpow_const_of_ne (neg_ne_zero.mpr nx)
    apply ((sm.rpow_const_of_ne (p:=96/91) vp.ne').mul ((minus.contDiffAt (isOpen_Ioi.mem_nhds vp)).comp x sm)).congr_of_eventuallyEq
    filter_upwards [isOpen_Iio.eventually_mem xn] with y yn
    change F y=(v y)^(96/91:ℝ)*rayVolume F (-1) (v y)
    rw [val (-1) (Real.rpow_pos_of_pos (neg_pos.mpr yn) _),show (v y)^(36/91:ℝ)= -y from raise (neg_pos.mpr yn),neg_one_mul,neg_neg]

#print axioms smooth_volume_ray
#print axioms smooth_leading_from_two_rays
end KiwiLean.R404.Triangular.RecordCross
end
