import KiwiLean.R404.DriveArcStack
import KiwiLean.R404.DriveArcLayer

/-! Any fixed number of nested full-wiring component tests in one
configuration have the product limit. The universal constants are
independent of how the chart is selected in each retained domain. -/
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

def nested (m : ℕ) (C : ℕ → Charts) (G : ℕ → Set ℂ → ℝ) :=
  stack m (fun _ _ V => Vᶜ) (fun i => layer (C i) (G i))

theorem nested_law {G : ℕ → Set ℂ → ℝ} (test : ∀ i, DomainTest (G i)) :
    ∃ b : ℕ → ℝ, ∀ C : ℕ → Charts, ∀ m : ℕ,
      Continuation (nested m C G) (∏ i ∈ Finset.range m, b i) := by
  choose b law using fun i => layer_law (test i)
  exact ⟨b,fun C m => stack_law (Y:=fun _ _ V => Vᶜ) (H:=fun i => layer (C i) (G i))
    m (fun i => law i _) (fun _ _ _ _ => disjoint_compl_right)
    (fun i => layer_exterior _ _)⟩

theorem nested_limit {G : ℕ → Set ℂ → ℝ} (test : ∀ i, DomainTest (G i)) :
    ∃ b : ℕ → ℝ, ∀ C : ℕ → Charts, ∀ m : ℕ, ∀ U : ℕ → Set Site,
      (∀ n, Domain (U n)) → Tendsto (fun n => radius (U n)) atTop atTop →
        Tendsto (fun n => ∫ ω, nested m C G n (U n) ω ∂crit) atTop
          (𝓝 (∏ i ∈ Finset.range m, b i)) := by
  obtain ⟨b,hb⟩ := nested_law test
  exact ⟨b,fun C m _ => (hb C m).limit⟩

#print axioms nested_limit

end Shadow

end
end KiwiLean.R404.Triangular.Drive
