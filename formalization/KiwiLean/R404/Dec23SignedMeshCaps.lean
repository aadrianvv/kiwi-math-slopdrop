import KiwiLean.R404.Dec23BiasMeshProbability
import KiwiLean.R398.ArmDomain
/-! Exact cancellation of the physical signed bias clock, including moving
meshes and the clipping convention at small radii. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real KiwiLean.R398.Arm
open scoped Topology

theorem canonical_scaled_dose (lam:ℝ):∀ᶠ R:ℝ in atTop,
     ((nearCriticalProbability lam R:ℝ)-(critical:ℝ))*R^(3/4:ℝ)=lam:=by
  filter_upwards [nearCriticalProbability_eventually_eq lam,eventually_gt_atTop (0:ℝ)] with R eq rp
  change ((nearCriticalProbability lam R:ℝ)-1/2)*_=_
  rw [eq,add_sub_cancel_left,mul_assoc,←Real.rpow_add rp,neg_add_cancel,Real.rpow_zero,mul_one]

theorem signed_mesh_caps {ι:Type*}{l:Filter ι}{R:ι→ℝ}(inf:Tendsto R l atTop)
    (p:ι→Icc (0:ℝ) 1){lam:ℝ}
    (dose:Tendsto (fun n=>((p n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)) l (𝓝 lam)):
    (∀ᶠ n in l,|(nearCriticalProbability lam (R n):ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)≤|lam|+1 ∧
                   |(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)≤|lam|+1) ∧
    Tendsto (fun n=>|(p n:ℝ)-(nearCriticalProbability lam (R n):ℝ)| * (R n)^(3/4:ℝ)) l (𝓝 0):=by
  have ref:=inf.eventually (canonical_scaled_dose lam)
  have pos:=inf.eventually (eventually_gt_atTop (0:ℝ))
  have norm (n:ι)(rp:0<R n)(a b:ℝ):|(a-b)*(R n)^(3/4:ℝ)|=|a-b| * (R n)^(3/4:ℝ):=by
    rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg rp.le _)]
  constructor
  · filter_upwards [pos,ref,dose.abs.eventually (Iio_mem_nhds (lt_add_one |lam|))] with n rp eq val
    have H:=congrArg abs eq
    rw [norm _ rp] at H val
    exact ⟨H.le.trans (le_add_of_nonneg_right zero_le_one),val.le⟩
  · have H:=(dose.sub_const lam).abs
    rw [sub_self,abs_zero] at H
    refine H.congr' ?_
    filter_upwards [pos,ref] with n rp eq
    change |((p n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)-lam|=_
    conv_lhs => rw [←eq]
    rw [←sub_mul,sub_sub_sub_cancel_right,norm _ rp]

theorem signed_mesh_window {ι:Type*}{l:Filter ι}{R:ι→ℝ}(inf:Tendsto R l atTop)
    (p:ι→Icc (0:ℝ) 1){lam:ℝ}
    (dose:Tendsto (fun n=>((p n:ℝ)-(critical:ℝ))*(R n)^(3/4:ℝ)) l (𝓝 lam)):
    ∀ᶠ n in l,|(p n:ℝ)-(critical:ℝ)|≤(|lam|+1)*(R n)^(-(3/4:ℝ)):=by
  filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ)),(signed_mesh_caps inf p dose).1] with n rp bound
  rw [Real.rpow_neg rp.le,←div_eq_mul_inv]
  exact (le_div_iff₀ (Real.rpow_pos_of_pos rp _)).mpr bound.2

#print axioms signed_mesh_window
end KiwiLean.R404.Triangular.RecordCross
