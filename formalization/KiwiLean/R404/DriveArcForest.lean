import KiwiLean.R404.DriveArcBundle
import KiwiLean.R404.DriveArcStack

/-! Universal finite product limits for successive families of jointly
painted regions, retaining the actual component after every level and
reusing the same site colors throughout. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section
open Metric
namespace Shadow
local notation "crit" => siteLaw critical

variable {V W B : Set Site} {ω ν : Config}

variable {g : ℕ → Set Site → Config → ℝ} {a L e : ℝ} {f : Config → ℝ}

variable {ι : Type} [Nonempty ι]

namespace Bundle

theorem series (s : ℕ → Finset ι) (w : ℕ → ι → ℝ)
    {G : ℕ → ι → Set ℂ → ℝ} {H : ℕ → ℕ → ι → Set ℂ → ℝ}
    (test : ∀ j i, VariableTest (fun n => H j n i) (G j i)) :
    ∃ b : ℕ → ℝ, ∀ R : ℕ → Rule ι, (∀ j, Widths (R j) (w j)) →
      ∀ Y : ℕ → Wiring, (∀ j n V, Domain V → Disjoint V (Y j n V)) →
      (∀ j n V, ∀ d : Domain V, ∀ i ∈ s j, ((R j n V d).marks i).white ⊆ Y j n V) →
      ∀ m : ℕ, ∀ U : ℕ → Set Site, (∀ n, Domain (U n)) →
        Tendsto (fun n => radius (U n)) atTop atTop →
        Tendsto (fun n => ∫ ω, stack m Y (fun j => sample (R j) (s j) (H j)) n (U n) ω ∂crit)
          atTop (𝓝 (∏ j ∈ Finset.range m, b j)) := by
  choose b ok using fun j => law (s j) (w j) (test j)
  refine ⟨b,?_⟩
  intro R width Y sep sub m U dom big
  have ext (j n V) (d : Domain V) : Exterior V (Y j n V) (sample (R j) (s j) (H j) n V) := by
    simp only [show sample (R j) (s j) (H j) n V = (R j n V d).value (s j) (H j n) by funext ω;simp [sample,d]]
    exact
      (R j n V d).exterior (s j) (H j n) (sub j n V d)
  exact (stack_law m (fun j => ok j _ (width j)) sep ext).limit dom big

#print axioms series

end Bundle

end Shadow

end
end KiwiLean.R404.Triangular.Drive
