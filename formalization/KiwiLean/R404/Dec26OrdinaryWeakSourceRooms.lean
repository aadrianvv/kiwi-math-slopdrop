import KiwiLean.R404.Dec26OrdinaryLoopOnlyRooms
import KiwiLean.R404.Dec26OrdinaryWeakSampler
import Mathlib.Tactic.NormNum

/-! No Skorokhod black box, no separately given weak loop law, no externally
coupled sequence, and no new joint or signed input. The first projection of
just coordinate zero of a single CCK red graph supplies the common loop
marginal weak convergence. The remaining graph inputs are strictly local. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped ENNReal Topology Classical
attribute [local instance] tileCoordinateMeas tileCoordinateBorel
variable {E : Type*} [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

theorem finite_open_from_red_graphs_alone {I : Type*} [Fintype I] (ν : Measure E) [IsProbabilityMeasure ν]
    (loops : ℕ → Config → E) (ml : ∀ n, Measurable (loops n)) (J : E → E) (iso : Isometry J)
    (reverse : ∀ n, ∀ᵐ w ∂siteLaw critical, loops n (flipColors w) = J (loops n w))
    (rooms : ∀ (a b o : ℝ × ℝ), aboutKernel o a b → OrdinaryRedRoom ν loops a b)
    (Q : I → Query) (accept : (I → Bool) → Prop) {h : ℝ} (pos : 0 < h) :
    ∃ d : I → ℝ, (∀ i, 0 < d i ∧ d i < h) ∧ ∃ v : ℝ, Tendsto (fun n => (siteLaw critical).real
      {x | accept fun i => decide (x ∈ (Q i).openAt (d i) (d i) n)}) atTop (𝓝 v) := by
  let test := rooms (-1,-1) (1,1) (0,0) (by norm_num [aboutKernel])
  have weak : TendstoInDistribution loops atTop id (fun _ => siteLaw critical) ν :=
    (test.red.red 0).continuous_comp (continuous_fst : Continuous (Prod.fst : E × TileCoordinate → E))
  let p (n : ℕ) : ProbabilityMeasure E := ⟨(siteLaw critical).map (loops n),inferInstance⟩
  have base : Tendsto p atTop (𝓝 (⟨ν,inferInstance⟩ : ProbabilityMeasure E)) := by
    simpa only [Measure.map_id] using weak.tendsto
  obtain ⟨U,law,lim⟩ := KiwiLean.R404.OrdinaryCouple.same_sample_from_weak base
  exact finite_open_from_ordinary_loops (ν.prod (volume : Measure (Set.Icc (0:ℝ) 1))) ν loops ml U law Prod.fst measurable_fst lim
    J iso reverse rooms Q accept pos

#print axioms finite_open_from_red_graphs_alone
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end
