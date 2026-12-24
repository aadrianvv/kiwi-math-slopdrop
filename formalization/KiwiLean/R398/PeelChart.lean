import KiwiLean.R398.PeelBreach

/-!
# Retaining a chart disk gives a quantitative bound on further log loss

The only chart data used here are a centered holomorphic map of the
unit disk into the stopped domain attaining its extremal derivative.
No inverse chart, boundary extension or derivative bound is assumed.
-/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Filter MeasureTheory Metric Real
open scoped Topology
noncomputable section

structure Chart (V : Set Site) where
  map : ℂ → ℂ
  zero : map 0 = 0
  diff : DifferentiableOn ℂ map (ball 0 1)
  into : MapsTo map (ball 0 1) (tileRegion V)
  extremal : ‖deriv map 0‖ = radius V

namespace Chart

variable {V : Set Site} (f : Chart V)

def image (r : ℝ) := f.map '' ball 0 r

theorem origin {r : ℝ} (p : 0 < r) : 0 ∈ f.image r :=
  ⟨0,mem_ball_self p,f.zero⟩

theorem inside {r : ℝ} (le : r ≤ 1) : f.image r ⊆ tileRegion V :=
  image_subset_iff.mpr (fun _ hx => f.into (ball_subset_ball le hx))

theorem connected {r : ℝ} (le : r ≤ 1) : IsPreconnected (f.image r) :=
  (convex_ball (0:ℂ) r).isPreconnected.image f.map
    (f.diff.continuousOn.mono (ball_subset_ball le))

theorem radius_lower {E : Set Site} (fin : E.Finite) {r : ℝ} (p : 0 < r)
    (le : r ≤ 1) (sub : f.image r ⊆ tileRegion E) :
    r * radius V ≤ radius E := by
  obtain ⟨R,b⟩ := tileRegion_bound fin
  let rates := {a | ∃ g : ℂ → ℂ, g 0 = 0 ∧ DifferentiableOn ℂ g (ball 0 1) ∧
    MapsTo g (ball 0 1) (tileRegion E) ∧ ‖deriv g 0‖ = a}
  have bound : BddAbove rates := by
    refine ⟨R,?_⟩
    rintro a ⟨g,zero,diff,into,rfl⟩
    have target : MapsTo g (ball 0 1) (closedBall (g 0) R) := by
      rw [zero]
      exact fun _ hx => b (into hx)
    simpa only [div_one] using Complex.norm_deriv_le_div_of_mapsTo_ball diff target zero_lt_one
  let scale := fun z : ℂ => (r:ℂ)*z
  have maps : MapsTo scale (ball 0 1) (ball 0 r) := by
    intro z hz
    rw [mem_ball,dist_zero_right] at hz ⊢
    rw [show scale z = (r:ℂ)*z from rfl,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p]
    exact mul_lt_of_lt_one_right p hz
  have scaled : MapsTo scale (ball 0 1) (ball 0 1) :=
    fun _ hz => ball_subset_ball le (maps hz)
  have d : HasDerivAt scale (r:ℂ) 0 :=
    ((hasDerivAt_id' (0:ℂ)).const_mul (r:ℂ)).congr_deriv (mul_one _)
  have fd := f.diff.differentiableAt
    (isOpen_ball.mem_nhds (scaled (mem_ball_self zero_lt_one)))
  apply le_csSup bound
  refine ⟨f.map ∘ scale,by simp [scale,f.zero],f.diff.comp (by unfold scale;fun_prop) scaled,
    fun z hz => sub ⟨scale z,maps hz,rfl⟩,?_⟩
  rw [(fd.hasDerivAt.comp 0 d).deriv,norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_pos p,
    show scale 0 = 0 by simp [scale],f.extremal,mul_comm]

end Chart

theorem log_late {x y δ : ℝ} (xp : 0 < x) (dp : 0 ≤ δ) (small : δ ≤ 1/2)
    (lower : (1-δ)*x ≤ y) : 0 < y ∧ log x - log y ≤ 2*δ := by
  have a : 0 < 1-δ := by linarith
  have yp := (mul_pos a xp).trans_le lower
  refine ⟨yp,?_⟩
  have le : x/y ≤ 1/(1-δ) := by
    rw [div_le_div_iff₀ yp a]
    linarith
  rw [← log_div xp.ne' yp.ne']
  apply (log_le_sub_one_of_pos (div_pos xp yp)).trans
  apply (sub_le_sub_right le 1).trans
  rw [sub_le_iff_le_add,div_le_iff₀ a]
  nlinarith

end
end KiwiLean.R398.Arm.Transform.Stop.Peel
