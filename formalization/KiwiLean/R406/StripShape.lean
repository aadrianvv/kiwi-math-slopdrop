import KiwiLean.R406.DiskLogs
import Mathlib.Analysis.Calculus.Deriv.Star

/-! Every radial product has an analytic logarithmic limit along each
ultrafilter of scales. We keep the analytic lift, including its symmetry. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Scaling

def value (f : ℂ → ℂ) (r : ℝ) (z : ℂ) := f (-(r:ℂ)*Complex.exp z)

def Tracks (u : Filter ℝ) (L : ℝ → ℝ) (f P : ℂ → ℂ) : Prop :=
  ∀ z ∈ strip π, Tendsto (fun r => log ‖value f r z‖ / L r) u (𝓝 (P z).re)

structure Shape (P : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ P (strip π)
  symm : ∀ z : ℂ, P (conj z) = conj (P z)
  upper : ∃ K : ℝ, 0 < K ∧ ∀ z ∈ strip π, (P z).re ≤ (2*exp z.re+1)*K
  axis : ∀ x : ℝ, 0 ≤ (P x).re

lemma real_mem (x : ℝ) : (x:ℂ) ∈ strip π := by simp [strip,pi_pos]

lemma conj_mem {z : ℂ} (hz : z ∈ strip π) : conj z ∈ strip π := by simpa [strip] using hz

variable {f : ℂ → ℂ} {L : ℝ → ℝ}

theorem Radial.nonzero (R : Radial f) {r : ℝ} (rp : 0 < r)
    {z : ℂ} (hz : z ∈ strip π) : value f r z ≠ 0 := by
  simpa only [value,slit_chart hz] using slit_nonzero R.axis rp (chart_mem hz)

theorem Radial.chart_limit (R : Radial f) (big : Tendsto L atTop atTop)
    (cal : Compatible L f) (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ P, DifferentiableOn ℂ P (strip π) ∧ Tracks (u : Filter ℝ) L f P := by
  have E (r : ℝ) : ∃ U, 0 < r → DiskLog L f r U := by
    by_cases hr : 0 < r
    · obtain ⟨U,hU⟩ := R.exists_diskLog L hr
      exact ⟨U,fun _ => hU⟩
    exact ⟨0,fun h => (hr h).elim⟩
  choose F hF using E
  have H : ∀ᶠ n in (u : Filter ℝ), DiskLog L f n (F n) :=
    ((eventually_gt_atTop 0).filter_mono hu).mono hF
  obtain ⟨P,dP,tP⟩ := disk_limit u (R.disk_bounds big cal hu H) (H.mono fun _ h => h.diff)
  refine ⟨P ∘ chart,dP.comp diff_chart (fun _ hz => chart_mem hz),fun z hz => ?_⟩
  have lim := (Complex.continuous_re.tendsto _).comp (tP _ (chart_mem hz))
  have C : Tendsto (fun r => log ‖f (-1)‖ / L r) (u : Filter ℝ) (𝓝 0) :=
    tendsto_const_nhds.div_atTop (big.mono_left hu)
  have T := lim.add C
  rw [add_zero] at T
  apply T.congr'
  filter_upwards [H,(eventually_gt_atTop 0).filter_mono hu] with r hr rp
  change (F r (chart z)).re + _ = _
  rw [hr.values _ (chart_mem hz),slit_chart hz,show f (-(r:ℂ)*Complex.exp z) = value f r z from rfl,norm_div,
    log_div (norm_ne_zero_iff.mpr (R.nonzero rp hz)) (norm_ne_zero_iff.mpr R.base),
    ←add_div,sub_add_cancel]

lemma Radial.norm_conj_value (R : Radial f) (r : ℝ) (z : ℂ) :
    ‖value f r (conj z)‖ = ‖value f r z‖ := by
  simpa only [value,map_mul,map_neg,Complex.conj_ofReal,Complex.exp_conj] using
    R.symmetric (-(r:ℂ)*Complex.exp z)

lemma Radial.large_on_axis (R : Radial f) (x : ℝ) :
    Tendsto (fun r => ‖value f r x‖) atTop atTop := by
  have E : Tendsto (fun r : ℝ => r*exp x) atTop atTop :=
    tendsto_id.atTop_mul_const (exp_pos x)
  have L := tendsto_exp_atTop.comp (tendsto_atTop_add_const_right _ (log ‖f (-1)‖) (R.level_big.comp E))
  apply L.congr'
  filter_upwards [E.eventually (eventually_gt_atTop 0)] with r rp
  change exp (level f (r*exp x) + log ‖f (-1)‖) = _
  rw [R.level_eq rp,sub_add_cancel,exp_log (norm_pos_iff.mpr (R.negative rp)),
    Complex.ofReal_mul,Complex.ofReal_exp,←neg_mul,value]

theorem Radial.limit (R : Radial f) (big : Tendsto L atTop atTop)
    (cal : Compatible L f) (u : Ultrafilter ℝ) (hu : (u : Filter ℝ) ≤ atTop) :
    ∃ P, Shape P ∧ Tracks (u : Filter ℝ) L f P := by
  obtain ⟨P,dP,tP⟩ := R.chart_limit big cal u hu
  let Q (z : ℂ) := (P z + conj (P (conj z))) / 2
  have E (z : ℂ) (hz : z ∈ strip π) : (Q z).re = (P z).re := by
    have H := tP _ (conj_mem hz)
    simp only [R.norm_conj_value] at H
    have h := tendsto_nhds_unique H (tP z hz)
    simp only [Q, Complex.div_ofNat_re,Complex.add_re,Complex.conj_re,h]
    ring
  refine ⟨Q,⟨?_,?_,?_,?_⟩,fun z hz => by rw [E z hz];exact tP z hz⟩
  · have D : DifferentiableOn ℂ (conj ∘ P ∘ conj) (strip π) := fun z hz =>
      (differentiableAt_conj_conj_iff.mpr (dP.differentiableAt
        ((strip_open π).mem_nhds (conj_mem hz)))).differentiableWithinAt
    exact (dP.add D).div_const _
  · intro z
    have e : conj (2:ℂ) = 2 := by rw [←one_add_one_eq_two,map_add,map_one]
    simp [Q,add_comm,e]
  · obtain ⟨K,kp,hK⟩ := cal
    refine ⟨K,kp,fun z hz => ?_⟩
    rw [E z hz]
    have C : Tendsto (fun r => log ‖f (-1)‖ / L r) (u : Filter ℝ) (𝓝 0) :=
      tendsto_const_nhds.div_atTop (big.mono_left hu)
    have H := (tP z hz).sub C
    rw [sub_zero] at H
    apply le_of_tendsto H
    apply Eventually.filter_mono hu
    filter_upwards [hK,eventually_ge_atTop 2,big.eventually (eventually_gt_atTop 0),
      R.level_big.eventually (eventually_ge_atTop 0)] with r hr rp bp lp
    have N := R.nonzero (by linarith : 0 < r) hz
    have U := R.upper_real rp lp bp hr N
    rwa [show f (-(r:ℂ)*Complex.exp z) = value f r z from rfl,norm_div,log_div (norm_ne_zero_iff.mpr N) (norm_ne_zero_iff.mpr R.base),
      sub_div,Complex.norm_exp] at U
  · intro x
    rw [E _ (real_mem x)]
    apply ge_of_tendsto (tP _ (real_mem x))
    apply Eventually.filter_mono hu
    filter_upwards [(R.large_on_axis x).eventually (eventually_ge_atTop 1),
      big.eventually (eventually_ge_atTop 0)] with r hr lr
    exact div_nonneg (log_nonneg hr) lr

end Scaling
end KiwiLean.R406
