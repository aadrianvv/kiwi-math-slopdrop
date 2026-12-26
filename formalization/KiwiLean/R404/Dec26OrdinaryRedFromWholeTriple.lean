import KiwiLean.R404.Dec26OrdinaryRedGraphList
import KiwiLean.R404.Dec26OrdinaryGraphProjection
import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

/-! No assumption that cluster order is continuous at the limit. Use
CCK's ordinary weak graph law of the *whole displayed padded sequence*
in its product topology, with their actual two-point cemetery entry.
Projection to each coordinate gives precisely the data of the red-only
cluster supplier. The base measure is the honest limiting loop marginal. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
open Set Filter MeasureTheory RimRead RimRead.CCKRoom TopologicalSpace KiwiLean.R404.GPSRoom
open KiwiLean.R398.Arm (critical)
open scoped Topology Classical
attribute [local instance] ensembleBorelMeas ensembleBorel tileCoordinateMeas tileCoordinateBorel
variable {Γ A E : Type*} [MeasurableSpace Γ] [TopologicalSpace A] [MeasurableSpace A]
    [BorelSpace A] [SecondCountableTopology A] [MetricSpace E] [MeasurableSpace E]
    [BorelSpace E] [SecondCountableTopology E] [CompleteSpace E]

def OrdinaryRedGraphList.of_CCK_triple
    (ρ : Measure Γ) [IsProbabilityMeasure ρ] (Q : Γ → A) (L : Γ → E) (ml : Measurable L)
    (loops : ℕ → Config → E) (quad : ℕ → Config → A)
    (V : ℕ → Set Site) (fv : ∀ n, (V n).Finite)
    (K : E → CartesianEnsemble) (mk : Measurable K)
    (src : ∀ (n:ℕ) (x:Config), FiniteListing (realTileBag (mesh_pos n) (V n ∩ {z | x z = true})
      ((fv n).subset inter_subset_left) (1/8)))
    (lim : ∀ x : E, FiniteListing (K x))
    (conn : ∀ x, ∀ C ∈ K x, IsPreconnected (C : Set (ℝ × ℝ)))
    (mr : ∀ n j, Measurable fun x => (src n x).padded cckPad j)
    (mg : ∀ j, Measurable fun x => (lim x).padded cckPad j)
    (B : Γ → (ℕ → TileCoordinate))
    (ae : ∀ᵐ z ∂ρ, B z = fun j => (lim (L z)).padded cckPad j)
    (weak : TendstoInDistribution (fun n (x:Config) => ((quad n x,loops n x),
      (fun j => (src n x).padded cckPad j))) atTop (fun z => ((Q z,L z),B z))
      (fun _ => siteLaw critical) ρ) :
    OrdinaryRedGraphList (ρ.map L) loops V fv := by
  refine ⟨K,mk,src,lim,conn,mr,mg,?_⟩
  let T (n:ℕ) (x:Config) : (A × E) × (ℕ → TileCoordinate) :=
    ((quad n x,loops n x),fun j => (src n x).padded cckPad j)
  let g (e:E) (j:ℕ) := (lim e).padded cckPad j
  have H := KiwiLean.R404.OrdinaryGraph.projected_graph (siteLaw critical) ρ T Q L B ml g
    (Measurable.of_eval mg) ae weak
  intro j
  exact H.continuous_comp (show Continuous (fun z : E × (ℕ → TileCoordinate) => (z.1,z.2 j)) from
    continuous_fst.prodMk ((continuous_apply j).comp continuous_snd))

#print axioms OrdinaryRedGraphList.of_CCK_triple
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.IntegerBags
end

