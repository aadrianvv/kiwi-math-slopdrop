import KiwiLean.R404.QuadJunction
import KiwiLean.R404.QuadSquareLimit
import KiwiLean.R404.QuadOrder

/-! Junction coordinates scale exactly along each run,
up to the diameter of a single hexagon. The two labels determine
the limits of both endpoints of a short arc. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open scoped ComplexConjugate
namespace Square
def limitPoint (w : Bool) (x : ℝ) : ℂ :=
  ⟨(if w then -2 else 2) + x/2, sqrt 3*x/2⟩

theorem at_mark {w : Bool} {j : ℕ → ℤ} {z : ℕ → ℂ} {a : ℝ}
    (lim : Tendsto (fun n => (((j n + rise w:ℤ):ℝ) / lengthScale n)) atTop (𝓝 a))
    (hit : ∀ᶠ n in atTop, z n ∈ triangle w n (j n)) :
    Tendsto (fun n => z n / (lengthScale n:ℂ)) atTop (𝓝 (limitPoint w a)) := by
  let x (n) : Site := (innerX w n,j n+rise w)
  have first : Tendsto (fun n => ((x n).1:ℝ)/lengthScale n) atTop
      (𝓝 (if w then -2 else 2)) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop 0] with n pos
    have ne : (n:ℝ) ≠ 0 := by positivity
    cases w <;> simp [x,innerX,lengthScale] <;> field_simp
  have second : Tendsto (fun n => ((x n).2:ℝ)/lengthScale n) atTop (𝓝 a) := lim
  have mid : Tendsto (fun n => center (x n)/(lengthScale n:ℂ)) atTop (𝓝 (limitPoint w a)) := by
    have both {f : ℕ → ℂ} {b : ℂ} (re : Tendsto (fun n => (f n).re) atTop (𝓝 b.re))
        (im : Tendsto (fun n => (f n).im) atTop (𝓝 b.im)) : Tendsto f atTop (𝓝 b) := by
      simpa only [Function.comp_apply,Complex.re_add_im] using
        ((Complex.continuous_ofReal.tendsto _).comp re).add
          (((Complex.continuous_ofReal.tendsto _).comp im).mul_const Complex.I)
    refine both ?_ ?_
    · refine (first.add (second.div_const 2)).congr ?_
      intro n
      rw [Complex.div_ofReal_re]
      change _ = (((x n).1:ℝ)+(x n).2/2)/lengthScale n
      ring
    refine ((second.const_mul (sqrt 3)).div_const 2).congr ?_
    intro n
    rw [Complex.div_ofReal_im]
    change _ = (sqrt 3*((x n).2:ℝ)/2)/lengthScale n
    ring
  apply mid.congr_dist
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (tendsto_const_nhds.div_atTop scale_big (a:=(1:ℝ)))
  filter_upwards [hit] with n h
  rw [dist_eq_norm,← sub_div,norm_div,← dist_eq_norm,dist_comm,Complex.norm_real,Real.norm_eq_abs,
    abs_of_nonneg (by unfold lengthScale;positivity)]
  exact div_le_div_of_nonneg_right (tile_bound h.1) (by unfold lengthScale;positivity)

#print axioms at_mark
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
