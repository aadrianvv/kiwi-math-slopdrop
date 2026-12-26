import KiwiLean.R398.PeelRadialLog
import KiwiLean.R398.PeelNested

/-! A uniform interior margin for the image of a smaller disk under a
univalent function. Only a lower bound for the derivative at zero enters. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

open Metric

def margin (m r s : ℝ) := m*s/1024 * (1-r/s)^(1024:ℝ)

theorem margin_pos {m r s : ℝ} (mp : 0 < m) (sp : 0 < s) (rs : r < s) :
    0 < margin m r s := by
  have p := sub_pos.mpr ((div_lt_one sp).mpr rs)
  unfold margin
  positivity

theorem interior_margin {f : ℂ → ℂ} {m r s : ℝ}
    (diff : DifferentiableOn ℂ f (ball 0 1)) (inj : InjOn f (ball 0 1))
    (base : m ≤ ‖deriv f 0‖) (sp : 0 < s) (rs : r < s) (small : s ≤ 1)
    {z : ℂ} (hz : ‖z‖ ≤ r) :
    ball (f z) (margin m r s) ⊆ f '' ball 0 s := by
  intro b hb
  by_contra absent
  let g := fun w : ℂ => (s:ℂ)*w
  have into (w : ℂ) (hw : w ∈ ball (0:ℂ) 1) : g w ∈ ball (0:ℂ) s := by
    rw [mem_ball,dist_zero_right,show g w = (s:ℂ)*w from rfl,norm_mul,Complex.norm_real,
      Real.norm_eq_abs,abs_of_pos sp]
    exact mul_lt_of_lt_one_right sp (mem_ball_zero_iff.mp hw)
  have use : MapsTo g (ball 0 1) (ball 0 1) := fun w h => ball_subset_ball small (into w h)
  have gd : HasDerivAt g (s:ℂ) 0 :=
    ((hasDerivAt_id' (0:ℂ)).const_mul (s:ℂ)).congr_deriv (mul_one _)
  have fd := diff.differentiableAt (isOpen_ball.mem_nhds (use (mem_ball_self zero_lt_one)))
  have sn := Complex.ofReal_ne_zero.mpr sp.ne'
  have one : InjOn g (ball 0 1) := fun _ _ _ _ h => mul_left_cancel₀ sn h
  obtain ⟨L⟩ := Distortion.lift zero_lt_one
    (diff.comp (show DifferentiableOn ℂ g (ball 0 1) by unfold g;fun_prop) use)
    (inj.comp one use) (fun w h e => absent ⟨g w,into w h,e⟩)
  have bnd := L.derivative zero_lt_one
  rw [(fd.hasDerivAt.comp 0 gd).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,
    abs_of_pos sp,show g 0 = 0 by simp [g]] at bnd
  have low : m*s/1024 ≤ dist ((f ∘ g) 0) b := by
    linarith only [mul_le_mul_of_nonneg_right base sp.le,bnd]
  have wz : ‖z/(s:ℂ)‖ ≤ r/s := by
    rw [norm_div,Complex.norm_real,Real.norm_eq_abs,abs_of_pos sp]
    exact div_le_div_of_nonneg_right hz sp.le
  have u := (div_lt_one sp).mpr rs
  have cap := L.clearance (wz.trans_lt u)
  have back : (f ∘ g) (z/(s:ℂ)) = f z := by simp [g,mul_div_cancel₀ _ sn]
  rw [back] at cap
  rw [mem_ball,dist_comm] at hb
  have p := rpow_le_rpow (sub_nonneg.mpr u.le) (sub_le_sub_left wz 1)
    (by norm_num : (0:ℝ) ≤ 1024)
  exact hb.not_ge ((mul_le_mul low p (rpow_nonneg (sub_nonneg.mpr u.le) _) dist_nonneg).trans cap)

#print axioms interior_margin

end
end KiwiLean.R404.Triangular.Drive
