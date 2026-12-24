import KiwiLean.R404.Dec24GPSRemoteCircuitShield
import KiwiLean.R404.Dec23GPSAreaCircle

/-! A second, distant observation in the original GPS annulus is insensitive
to every colour inside an intervening white circuit. This statement is about
the actual hexagonal tiles that meet the Euclidean circle, not about an
artificially wired rim. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Real Metric KiwiLean.R398.Arm Pivotal
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile KiwiLean.R404.GPSOccupation

theorem physical_gate_ignores_shield_interior (C : LatticeCycle) {u v : Config}
    (openC : C.vertices ⊆ openSites u) (same : ∀z∉C.inside 0,u z=v z)
    {o : ℂ} {B : ℝ} (room : ∀z∈C.inside 0,dist (center z) o+1<B)
    {y : Site} (out : y∉C.inside 0) :
    occupiedCircleGate o B u y ↔ occupiedCircleGate o B v y := by
  have eqs : openSites u \ C.inside 0 = openSites v \ C.inside 0 := by
    ext z
    constructor
    · exact fun hz => ⟨(same z hz.2).symm.trans hz.1,hz.2⟩
    · exact fun hz => ⟨(same z hz.2).trans hz.1,hz.2⟩
  have oc : C.vertices ⊆ openSites v := fun z h =>
    (same z (fun k => disjoint_left.mp (C.inside_disjoint_vertices 0) k h)).symm.trans (openC h)
  have rim (s : Site) (h : ∃w∈tile s, dist w o=B) : s∉C.inside 0 := by
    rintro inside
    obtain ⟨w,wt,hit⟩ := h
    have d := dist_triangle w (center s) o
    linarith only [d,tile_bound wt,room s inside,hit]
  constructor
  · rintro ⟨s,w,h⟩
    have p := (delete_open_circuit_interior C openC out (rim s h)).mp w
    rw [eqs] at p
    exact ⟨s,p.mono sdiff_subset,h⟩
  · rintro ⟨s,w,h⟩
    have p := (delete_open_circuit_interior C oc out (rim s h)).mp w
    rw [←eqs] at p
    exact ⟨s,p.mono sdiff_subset,h⟩

#print axioms physical_gate_ignores_shield_interior
end KiwiLean.R404.Triangular.RecordCross
end
