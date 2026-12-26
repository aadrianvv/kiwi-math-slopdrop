import KiwiLean.R404.QuadLaw
import KiwiLean.R404.QuadPlacement

/-! Signed joint limits for top-masked boards. Each finite
union must admit a placement with separated angular gaps, no
limiting mark positions need to be specified. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

open KiwiLean.R404.GPSRoom.Signals

variable {ι : Type} {s : ℕ → ℕ} {B : ℕ → Set Site} {K : ι → ℕ → Set Site}

theorem patterns (sp : ∀ᶠ n in atTop, 0 < s n)
    (sky : ∀ i, ∀ᶠ n in atTop, TopMask (s n) (K i n))
    (physical : ∀ F : Finset ι, F.Nonempty →
      Nonempty (Placement s (fun n => B n \ ⋃ i ∈ F, K i n)))
    (f : ℕ → ι) (m : ℕ) (u : Tape) :
    ∃ v, Tendsto (fun n => (siteLaw critical).real
      (answers (test s B K ∘ f) n ⁻¹' word m u)) atTop (𝓝 v) := by
  have law : Family s B K :=
    ⟨sp,sky,fun F h => (physical F h).elim fun p => p.layout⟩
  exact law.all_patterns f m u

#print axioms patterns

end
end KiwiLean.R404.Triangular.QuadLimit
