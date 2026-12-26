import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.GroupTheory.GroupAction.Defs

/-! Fréchet distance of oriented loops is not Hausdorff distance on their
planar traces. It *is* Hausdorff distance on the **closed orbits inside the
supremum metric on parametrizations**. This calculation needs no optimal
homeomorphism or compactness of the reparametrization group. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryFrechet
open Set Metric
open scoped ENNReal
variable {T : Type*} [PseudoEMetricSpace T] (G : Subgroup (T ≃ᵢ T))

def orbit (u : T) : Set T := Set.range fun g : G => g.1 u

theorem closed_orbit_edist (u v : T) :
    hausdorffEDist (closure (orbit G u)) (closure (orbit G v)) =
      ⨅ g : G, edist u (g.1 v) := by
  rw [hausdorffEDist_closure]
  apply le_antisymm
  · apply le_iInf; intro g
    apply hausdorffEDist_le_of_mem_edist
    · rintro _ ⟨k,rfl⟩
      exact ⟨k.1 (g.1 v),⟨k*g,rfl⟩,(k.1.edist_eq u (g.1 v)).le⟩
    · rintro _ ⟨k,rfl⟩
      refine ⟨k.1 ((g⁻¹).1 u),⟨k*g⁻¹,rfl⟩,?_⟩
      rw [k.1.edist_eq,edist_comm]
      have h := g.1.edist_eq ((g⁻¹).1 u) v
      simpa only [Subgroup.coe_inv,IsometryEquiv.apply_inv_self] using h.symm.le
  · have hu : u ∈ orbit G u := ⟨1,rfl⟩
    have h := infEDist_le_hausdorffEDist_of_mem (t := orbit G v) hu
    simpa only [orbit,infEDist,iInf_range] using h

#print axioms closed_orbit_edist
end KiwiLean.R404.OrdinaryFrechet
end


