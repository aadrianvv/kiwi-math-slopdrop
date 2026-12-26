import KiwiLean.R404.Dec26OrdinaryLoopColour
import Mathlib.Topology.UniformSpace.Closeds
import Mathlib.Topology.Sets.VietorisTopology

/-! The exact ordinary stochastic datum: weak convergence of each
red-only *unmarked* closed-hex component coordinate jointly with the
oriented critical loop ensemble. No assertion for signed configurations,
ranked/conditioned rings, joint colour panels or terminal apertures. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398 (flipColors)
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel

abbrev TileCoordinate := NonemptyCompacts (ℝ × ℝ)
local instance tileCoordinateMeas : MeasurableSpace TileCoordinate := borel _
local instance tileCoordinateBorel : BorelSpace TileCoordinate := ⟨rfl⟩

variable {E Ω : Type*} [MetricSpace E] [MeasurableSpace E] [BorelSpace E]
    [SecondCountableTopology E] [CompleteSpace E] [MeasurableSpace Ω]

structure OrdinaryRedGraphList (ν : Measure E) [IsProbabilityMeasure ν]
    (loops : ℕ → Config → E) (V : ℕ → Set Site) (fv : ∀ n, (V n).Finite) where
  K : E → CartesianEnsemble
  measurableLimit : Measurable K
  src : ∀ (n : ℕ) (x : Config), FiniteListing (realTileBag (mesh_pos n) (V n ∩ {z | x z = true})
    ((fv n).subset inter_subset_left) (1/8))
  lim : ∀ x : E, FiniteListing (K x)
  connected : ∀ x, ∀ C ∈ K x, IsPreconnected (C : Set (ℝ × ℝ))
  measuredRead : ∀ n j, Measurable fun x => (src n x).padded cckPad j
  measuredLimitRead : ∀ j, Measurable fun x => (lim x).padded cckPad j
  red : ∀ j, TendstoInDistribution (fun n (x : Config) => (loops n x,(src n x).padded cckPad j))
        atTop (fun x => (x,(lim x).padded cckPad j)) (fun _ => siteLaw critical) ν

def OrdinaryRedGraphList.from_original_loops (μ : Measure Ω) [IsProbabilityMeasure μ]
    (F : ℕ → Ω → Config) (mp : ∀ n, MeasurePreserving (F n) μ (siteLaw critical))
    (ν : Measure E) [IsProbabilityMeasure ν] (loops : ℕ → Config → E)
    (ml : ∀ n, Measurable (loops n)) (X : Ω → E) (mx : Measurable X)
    (J : E → E) (iso : Isometry J) (reverse : ∀ n, ∀ᵐ u ∂siteLaw critical,
        loops n (flipColors u) = J (loops n u))
    (base : TendstoInMeasure μ (fun n z => loops n (F n z)) atTop X)
    (V : ℕ → Set Site) (fv : ∀ n, (V n).Finite)
    (R : OrdinaryRedGraphList ν loops V fv) (c : Bool) :
    FullTileList μ F mesh mesh_pos V fv c (1/8) := by
  let T (z : Ω) : E := if c then X z else J (X z)
  have mT : Measurable T := by
    cases c
    · exact iso.continuous.measurable.comp mx
    · exact mx
  apply FullTileList.from_red
  refine ⟨R.K ∘ T,R.measurableLimit.comp mT,(fun n z => R.src n (redRepresentative c (F n z))),
    (fun z => R.lim (T z)),(fun z => R.connected (T z)),?_,?_⟩
  · intro j
    exact ((R.measuredLimitRead j).comp mT).dist measurable_const
  · intro j
    exact same_field_from_one_red_graph μ F mp ν loops ml (fun n x => (R.src n x).padded cckPad j)
      (fun n => R.measuredRead n j) X mx J iso reverse base (fun x => (R.lim x).padded cckPad j)
      (R.measuredLimitRead j) (R.red j) c

#print axioms OrdinaryRedGraphList.from_original_loops
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

