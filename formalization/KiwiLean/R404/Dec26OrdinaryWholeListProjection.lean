import KiwiLean.R404.Dec26OrdinaryGraphProjection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! A single weak limit for the CCK triple with the whole padded list
in its product topology provides every needed coordinate graph with no
separate finite-family convergence assumption. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryGraph
open Set Filter MeasureTheory
open scoped Topology
variable {Ω Γ A E Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Γ]
    [TopologicalSpace A] [MeasurableSpace A] [TopologicalSpace E] [MeasurableSpace E]
    [TopologicalSpace Y] [MeasurableSpace Y]
    [OpensMeasurableSpace ((A × E) × (ℕ → Y))] [BorelSpace (E × (ℕ → Y))] [BorelSpace (E × Y)]

theorem whole_list_coordinates (μ : Measure Ω) [IsProbabilityMeasure μ]
    (ρ : Measure Γ) [IsProbabilityMeasure ρ] (T : ℕ → Ω → (A × E) × (ℕ → Y))
    (Q : Γ → A) (L : Γ → E) (B : Γ → (ℕ → Y)) (ml : Measurable L)
    (qua : E → A) (mq : Measurable qua) (cluster : A × E → (ℕ → Y)) (mc : Measurable cluster)
    (fl : ∀ᵐ z ∂ρ, Q z = qua (L z)) (fb : ∀ᵐ z ∂ρ, B z = cluster (Q z,L z))
    (weak : TendstoInDistribution T atTop (fun z => ((Q z,L z),B z)) (fun _ => μ) ρ) (j : ℕ) :
    TendstoInDistribution (fun n z => ((T n z).1.2,(T n z).2 j)) atTop
      (fun e => (e,cluster (qua e,e) j)) (fun _ => μ) (ρ.map L) := by
  have H := projected_observation μ ρ T Q L B ml qua mq cluster mc fl fb weak
  exact H.continuous_comp (show Continuous (fun z : E × (ℕ → Y) => (z.1,z.2 j)) from
    continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

#print axioms whole_list_coordinates
end KiwiLean.R404.OrdinaryGraph
end
