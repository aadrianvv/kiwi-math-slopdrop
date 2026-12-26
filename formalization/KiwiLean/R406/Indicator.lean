import KiwiLean.R406.UniqueShape
import KiwiLean.R406.FirstSector

/-! Compact-ray limits give sharp two-sided estimates in the slit plane.
Product monotonicity supplies the missing upper estimate on the cut. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate

namespace Scaling
namespace Radial
variable {f : ℂ → ℂ} {a d : ℝ} {L : ℝ → ℝ} (R : Radial f)
include R

lemma cut_compare {r : ℝ} (rp : 0 ≤ r) (s : ℝ) :
    ‖f (r:ℂ)‖ ≤ ‖f (ray s r)‖ := by
  apply R.compare
  · exact (Complex.re_le_norm _).trans_eq ((norm_ray rp s).trans (Complex.ofReal_re _).symm)
  rw [Complex.norm_real,norm_eq_abs,abs_of_nonneg rp,norm_ray rp]

lemma cut_upper (H : ∀ t : ℝ, |t| < π →
    Upper L (fun r => f (ray t r)) (d * profile a t)) :
    Upper L (fun r => f r) (d * profile a π) := by
  intro b hb
  have C : Continuous (fun t => d * profile a t) := by unfold profile;fun_prop
  have T := (C.tendsto π).mono_left (nhdsWithin_le_nhds (s := Iio π))
  have E : ∀ᶠ t : ℝ in 𝓝[<] π, |t| < π ∧ d * profile a t < b := by
    filter_upwards [T.eventually (gt_mem_nhds hb),self_mem_nhdsWithin,
      mem_nhdsWithin_of_mem_nhds (lt_mem_nhds pi_pos)] with t h ht tp
    exact ⟨by rwa [abs_of_pos tp],h⟩
  obtain ⟨t,ht,bt⟩ := E.exists
  filter_upwards [H t ht b bt,eventually_ge_atTop 0] with r hr rp
  exact (R.cut_compare rp t).trans hr

lemma rates (big : Tendsto L atTop atTop) (lim : Tracks atTop L f (model a d))
    {t : ℝ} (ht : |t| < π) : Rates L (fun r => f (ray t r)) (d * profile a t) := by
  have H := lim (slide t 0) (by simpa [strip,slide_im] using ht)
  have m : PowerShape (model a d) a d := fun _ _ => rfl
  rw [m.ray ht] at H
  simp only [value,slide,zero_add] at H
  change Tendsto (fun r => log ‖f (ray t r)‖ / L r) atTop (𝓝 (d * profile a t)) at H
  have nz : ∀ᶠ r in atTop, 0 < ‖f (ray t r)‖ := by
    filter_upwards [eventually_gt_atTop 0] with r rp
    apply norm_pos_iff.mpr
    simpa only [value,slide,zero_add,ray,rot] using R.nonzero rp
      (show slide t 0 ∈ strip π by simpa [strip,slide_im] using ht)
  constructor
  · intro b hb
    filter_upwards [nz,big.eventually (eventually_gt_atTop 0),H.eventually (gt_mem_nhds hb)]
      with r nr lp hr
    exact ((log_le_iff_le_exp nr).mp (div_le_iff₀ lp |>.mp (le_of_lt hr)))
  intro b hb
  filter_upwards [nz,big.eventually (eventually_gt_atTop 0),H.eventually (lt_mem_nhds hb)]
    with r nr lp hr
  exact ((le_log_iff_exp_le nr).mp (le_div_iff₀ lp |>.mp (le_of_lt hr)))

theorem indicator (big : Tendsto L atTop atTop) (lim : Tracks atTop L f (model a d)) :
    ScaledIndicator L a d f := by
  have U (t : ℝ) (ht : |t| < π) := (R.rates big lim ht).up
  refine ⟨fun t ht => ?_,fun _ ht => (R.rates big lim ht).down⟩
  rcases ht.eq_or_lt with h|h
  · have K := R.cut_upper U
    rcases le_total 0 t with tp|tn
    · rw [abs_of_nonneg tp] at h
      simpa only [h,ray,rot_pi,neg_mul_neg,mul_one] using K
    rw [abs_of_nonpos tn,neg_eq_iff_eq_neg] at h
    simpa only [h,OpenGap.profile_neg,ray,rot_neg,rot_pi,map_neg,map_one,neg_mul_neg,mul_one] using K
  exact U t h

end Radial
end Scaling
end KiwiLean.R406
