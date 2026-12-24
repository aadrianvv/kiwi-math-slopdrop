import KiwiLean.R404.Dec24NolinStripSource
/-! Remove the two uncolored sides from the actual ordinary Nolin rectangle.
Only half the window is needed, hence no large-scale ratio assumption. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory Clock RectPivotal
open scoped ENNReal Topology
theorem strips_open {p:ℝ→Bias}{d q:ℝ}(dp:0<d)
    (H:∀ᶠ R:ℝ in atTop,∀ n:ℕ,3≤n→(n:ℝ)≤d*R →
       q≤(siteLaw (p R)).real (relaxedHorizontal (-1) (-1) (803*n) n)) :
    ∀ᶠ R:ℝ in atTop,∀ n:ℕ,1≤n→(n:ℝ)≤(d/2)*R →
       q≤(siteLaw (p R)).real (horizontalRect 0 0 (803*n) n) := by
  filter_upwards [H,eventually_ge_atTop (4/d)] with R prior big n hn hi
  have large := (div_le_iff₀ dp).mp big
  have : ((n+2:ℕ):ℝ)≤d*R := by push_cast;linarith only [large,hi]
  exact (prior _ (by omega) this).trans (measureReal_mono (strip_trim hn))

#print axioms strips_open
end KiwiLean.R404.Triangular.OrdinaryArms
