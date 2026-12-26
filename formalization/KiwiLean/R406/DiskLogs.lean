import KiwiLean.R406.DiskChart
import KiwiLean.R406.Levels
import KiwiLean.R406.FactorLog

/-! Compactness of normalized logarithms on the slit plane, pulled back
to the unit disk. The scale may come from a different radial product. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R406
open Set Filter Real
open scoped Topology ComplexConjugate
open Metric

namespace Scaling

variable {f : ℂ → ℂ} {L : ℝ → ℝ}

def Compatible (L : ℝ → ℝ) (f : ℂ → ℂ) : Prop :=
  ∃ K : ℝ, 0 < K ∧ ∀ᶠ r in atTop, level f r ≤ K * L r

structure DiskLog (L : ℝ → ℝ) (f : ℂ → ℂ) (r : ℝ) (U : ℂ → ℂ) : Prop where
  diff : DifferentiableOn ℂ U (ball 0 1)
  zero : U 0 = ↑(level f r / L r)
  values : ∀ z ∈ ball (0:ℂ) 1,
    (U z).re = log ‖f (-(r:ℂ) * slit z) / f (-1)‖ / L r

theorem Radial.exists_diskLog (R : Radial f) (L : ℝ → ℝ) {r : ℝ} (rp : 0 < r) :
    ∃ U, DiskLog L f r U := by
  let g (z : ℂ) := f (-(r:ℂ) * slit z)
  have dg : DifferentiableOn ℂ g (ball 0 1) :=
    R.entire.comp_differentiableOn (diff_slit.const_mul _)
  have g0 : g 0 = f (-(r:ℂ)) := by simp [g,slit_zero]
  obtain ⟨V,v0,dv,e⟩ := disk_log zero_lt_one dg
    (fun z hz => slit_nonzero R.axis rp hz)
  refine ⟨fun z => (V z + level f r) / L r, (dv.add_const _).div_const _,?_,?_⟩
  · simp [v0]
  · intro z hz
    change ((V z + ↑(level f r)) / ↑(L r)).re = log ‖g z / f (-1)‖ / L r
    rw [Complex.div_ofReal_re,Complex.add_re,Complex.ofReal_re,e z hz,g0,
      mul_div_right_comm,norm_mul,Complex.norm_exp,log_mul
      (norm_pos_iff.mpr (div_ne_zero (R.negative rp) R.base)).ne' (exp_pos _).ne',
      log_exp,level,add_comm]

theorem Radial.upper_real (R : Radial f) {r : ℝ} (rp : 2 ≤ r) (lp : 0 ≤ level f r)
    (bp : 0 < L r) {K : ℝ} (cal : level f r ≤ K * L r)
    {z : ℂ} (nz : f (-(r:ℂ)*z) ≠ 0) :
    log ‖f (-(r:ℂ)*z) / f (-1)‖ / L r ≤ (2*‖z‖+1) * K := by
  rw [div_le_iff₀ bp,mul_assoc]
  exact (R.level_bound rp lp nz).trans (mul_le_mul_of_nonneg_left cal (by positivity))

theorem Radial.disk_bounds (R : Radial f) (big : Tendsto L atTop atTop)
    (cal : Compatible L f) {u : Filter ℝ} (hu : u ≤ atTop) {F : ℝ → ℂ → ℂ}
    (h : ∀ᶠ n in u, DiskLog L f n (F n)) : LocallyBounded u F := by
  obtain ⟨K,kp,hK⟩ := cal
  intro r rp rl
  obtain ⟨s,rs,sl⟩ := exists_between rl
  obtain ⟨B,hb,b⟩ := slit_bound sl
  have sp := rp.trans rs
  let M := (2*B+1)*K
  have mp : 0 < M := by unfold M;positivity
  have dp := sub_pos.mpr rs
  refine ⟨2*M*r/(s-r) + K*(s+r)/(s-r),by positivity,?_⟩
  filter_upwards [h,hK.filter_mono hu,(eventually_ge_atTop 2).filter_mono hu,
    (big.eventually (eventually_gt_atTop 0)).filter_mono hu,
    (R.level_big.eventually (eventually_ge_atTop 0)).filter_mono hu]
    with n H kn np bp lp
  have Bn : MapsTo (F n) (ball 0 s) {z | z.re ≤ M} := by
    intro w hw
    have Hs := ball_subset_ball sl.le hw
    change (F n w).re ≤ M
    rw [H.values w Hs]
    apply (R.upper_real np lp bp kn (slit_nonzero R.axis (by linarith) Hs)).trans
    exact mul_le_mul_of_nonneg_right (by linarith [b w hw]) kp.le
  have hn : ‖F n 0‖ ≤ K := by
    rw [H.zero,Complex.norm_real,norm_eq_abs,abs_of_nonneg (div_nonneg lp bp.le)]
    exact (div_le_iff₀ bp).mpr kn
  intro z hz
  have zr := mem_ball_zero_iff.mp hz
  apply (Complex.borelCaratheodory mp (H.diff.mono (ball_subset_ball sl.le)) Bn sp
    (ball_subset_ball rs.le hz)).trans
  gcongr

end Scaling
end KiwiLean.R406
