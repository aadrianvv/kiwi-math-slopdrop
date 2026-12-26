import KiwiLean.R404.QuadAligned

/-! A joint critical crossing law from only conformal data
of the board with all masks removed. The individual paths can
overlap and can have different sets of admissible vertices. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

variable {s : ℕ → ℕ} {B : ℕ → Set Site} {z : Triple}

def Layout (s : ℕ → ℕ) (B : ℕ → Set Site) (z : Triple) : Prop :=
  Spaced z ∧ ∀ R δ : ℝ, 0 < δ → ∀ᶠ n in atTop,
    ∃ (V : Set Site) (dom : Domain V) (D : Pointed V) (u : Triple) (c : Site),
      R ≤ radius V ∧ dist u z < δ ∧ Aligned (s n) (B n) c (D.quad dom u)

theorem Layout.limit (h : Layout s B z) (sp : ∀ᶠ n in atTop, 0 < s n) :
    Tendsto (fun n => (siteLaw critical).real (horizontal (s n) (B n))) atTop (𝓝 (Phi z)) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  obtain ⟨R,δ,dp,est⟩ := h.1.uniform ep
  filter_upwards [h.2 R δ dp,sp] with n ok pos
  obtain ⟨V,dom,D,u,c,big,near,a⟩ := ok
  rw [Real.dist_eq,a.price pos]
  exact est dom D big u near

theorem joint_limit {ι : Type} [Nonempty ι] {K : ι → ℕ → Set Site}
    (sp : ∀ᶠ n in atTop, 0 < s n)
    (masks : ∀ᶠ n in atTop, ∀ i, TopMask (s n) (K i n))
    (h : Layout s (fun n => B n \ ⋃ i, K i n) z) :
    Tendsto (fun n => (siteLaw critical).real (⋂ i, horizontal (s n) (B n \ K i n)))
      atTop (𝓝 (Phi z)) := by
  apply (h.limit sp).congr'
  filter_upwards [sp,masks] with n pos ok
  rw [masked_joint pos ok]

#print axioms joint_limit

end
end KiwiLean.R404.Triangular.QuadLimit
