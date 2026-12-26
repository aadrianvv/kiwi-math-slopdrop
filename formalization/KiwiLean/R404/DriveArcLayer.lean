import KiwiLean.R404.DriveArcUnit
import KiwiLean.R404.DriveCoreUniversal

/-! A test for the full white component under a chart selected anew in
each domain. This gives a first nontrivial continuation on every domain. -/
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

theorem full (dom : Domain V) (ω : Config) : region V Vᶜ ω = core V ω := by
  obtain ⟨S⟩ := Strategy.exists_strategy (W:=Vᶜ) dom.1
  exact (computes S disjoint_compl_right dom.2.2.1).symm.trans (S.correct (valid_initial dom ω))

abbrev Charts := ℕ → ∀ V, Domain V → Pointed V

def layer (C : Charts) (G : Set ℂ → ℝ) (n : ℕ) (V : Set Site) (ω : Config) :=
  if d : Domain V then G ((C n V d).relative '' tileRegion (core V ω)) else 0

theorem layer_exterior (C : Charts) (G : Set ℂ → ℝ) (n : ℕ) (V : Set Site) (dom : Domain V) :
    Exterior V Vᶜ (layer C G n V) := by
  intro ω ν he
  simp only [layer,dite_eq_left dom,← full dom,region_stable (B:=Vᶜ) Subset.rfl he]

theorem layer_law {G : Set ℂ → ℝ} (test : DomainTest G) :
    ∃ L, ∀ C : Charts, Continuation (layer C G) L := by
  obtain ⟨L,est⟩ := uniform_core test
  refine ⟨L,fun C => UniformMean.continuation ?_ ?_ ?_⟩
  · intro ε ep
    obtain ⟨A,u⟩ := est ε ep
    refine ⟨A,?_⟩
    intro n _ V d big
    simp only [layer,dite_eq_left d]
    exact u _ d big _
  · intro n V ω ν he
    simp only [layer,core_local he]
  intro n V ω
  unfold layer
  split
  · exact test.unit _
  exact ⟨le_rfl,zero_le_one⟩

#print axioms layer_law

end Shadow

end
end KiwiLean.R404.Triangular.Drive
