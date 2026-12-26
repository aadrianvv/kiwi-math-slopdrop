import KiwiLean.R404.TileInterior
import KiwiLean.R398.PeelCutStrip

/-! Finite area yields arbitrarily small concentric
crosscuts near each boundary point with arbitrarily small image
diameter. The inverse map is only defined on the open disk here. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Mapping

open Crosscut Real
variable {g : ℂ → ℂ} {b : ℂ} {R δ ε : ℝ}

theorem small_cut (gd : DifferentiableOn ℂ g (ball 0 1)) (inj : InjOn g (ball 0 1))
    (cap : MapsTo g (ball 0 1) (ball 0 R)) (rp : 0 < R)
    (unit : ‖b‖ = 1) (dp : 0 < δ) (ep : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ r < δ ∧ ∀ u ∈ ball (0:ℂ) 1, ∀ v ∈ ball (0:ℂ) 1,
      dist u b = r → dist v b = r → dist (g u) (g v) ≤ ε := by
  let F := g ∘ polar b
  have diff : DifferentiableOn ℂ F Crosscut.strip :=
    gd.comp (by unfold polar;fun_prop) (polar_into unit)
  have ih : InjOn F Crosscut.strip := inj.comp (polar_injective unit) (polar_into unit)
  obtain ⟨int,bound⟩ := area strip_open diff ih rp (cap.comp (polar_into unit))
  let τ := ε/5
  have tp : 0 < τ := by unfold τ;positivity
  let d := (4*R^2+1)/τ^2
  have hp : 0 < d := by unfold d;positivity
  have lt : log δ-d < log δ := sub_lt_self _ hp
  have sm : 4*R^2 < (log δ - (log δ-d))*τ^2 := by
    rw [sub_sub_cancel,show d = (4*R^2+1)/τ^2 from rfl,div_mul_cancel₀ _ (pow_ne_zero _ tp.ne')]
    exact lt_add_one _
  obtain ⟨x,hx,i,k⟩ := slice int (energy_nonneg _ _) lt (bound.trans_lt sm)
  refine ⟨exp x,exp_pos _,(Real.lt_log_iff_exp_lt dp).mp hx.2,?_⟩
  intro u hu v hv eu ev
  obtain ⟨s,a,rfl⟩ := polar_onto unit hu eu
  obtain ⟨t,c,rfl⟩ := polar_onto unit hv ev
  obtain ⟨short,arc⟩ := strip_interval c a
  exact (short_arc strip_open diff tp i k short arc).trans_eq (by unfold τ;ring)

#print axioms small_cut

end Mapping

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
