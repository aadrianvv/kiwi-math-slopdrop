import KiwiLean.R404.QuadSquareInset

/-! Pointwise convergence of the normalized charts up to
the entire closed rhombus, with arbitrary moving physical points.
The limiting conformal coordinate depends only on the limiting
rescaled position. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def inside (n : ℕ) := closure (tileRegion (sites n))

theorem chart_limit {z : ℕ → ℂ} {a : ℂ}
    (mem : ∀ᶠ n in atTop, z n ∈ inside n)
    (lim : Tendsto (fun n => z n / (lengthScale n:ℂ)) atTop (𝓝 a)) :
    ∃ b, Tendsto (fun n => (charts n).project (z n)) atTop (𝓝 b) := by
  let R (n : ℕ) (x : Site) := x ∈ sites (n-2) ∧ dist (z n) (center x) ≤ 5 ∧
    dist ((charts n).project (z n)) ((charts n).project (center x)) ≤ 9*meshAt n
  let x (n) := if h : ∃ w, R n w then h.choose else 0
  have good : ∀ᶠ n in atTop, R n (x n) := by
    filter_upwards [mem,eventually_ge_atTop 4] with n hn big
    have e : ∃ w, R n w := inset big hn
    rw [show x n = e.choose from dite_eq_left e]
    exact e.choose_spec
  have t : Tendsto (fun n => center (x n)/(lengthScale n:ℂ)) atTop (𝓝 a) := by
    apply lim.congr_dist
    apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
      _ (tendsto_const_nhds.div_atTop scale_big (a:=(5:ℝ)))
    filter_upwards [good] with n hn
    rw [dist_eq_norm,← sub_div,norm_div,← dist_eq_norm,Complex.norm_real,Real.norm_eq_abs,
      abs_of_nonneg (by unfold lengthScale;positivity)]
    exact div_le_div_of_nonneg_right hn.2.1 (by unfold lengthScale;positivity)
  have mark : Landmark sites lengthScale (fun n => center (x n)) := by
    refine ⟨4,a,by norm_num,?_,t⟩
    filter_upwards [good,eventually_ge_atTop 4] with n hn big
    exact cone big hn.1
  obtain ⟨b,ok⟩ := (mark.stable charts scales).limit charts
  refine ⟨b,ok.congr_dist ?_⟩
  apply squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg)
    _ (show Tendsto (fun n => 9*meshAt n) atTop (𝓝 0) by
      simpa only [mul_zero] using mesh_small.const_mul 9)
  filter_upwards [good] with n hn
  rw [dist_comm]
  exact hn.2.2

#print axioms chart_limit
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
