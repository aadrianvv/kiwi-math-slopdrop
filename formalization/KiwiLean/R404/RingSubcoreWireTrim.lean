import KiwiLean.R404.RingWireDefs
import KiwiLean.R404.RingDualFaults
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.RimRead
theorem subcore_wire_trim {V:Set Site} (D:Pointed V) (z:Triple) {g e cut out s:ℝ}
    (gp:0<g) (first:g≤z 0) (mid:g≤z 1-z 0) (third:g≤z 2-z 1) (last:g≤2*π-z 2)
    (mesh:D.Mesh e) (ep:0<e) (fine:9*e≤cut) (low:out+e≤g/8)
    (small:10*s<1) (room:10*s+tileConstant*(radius V)^(-holder)<1)
    (deep:out≤1-(10*s+2*(tileConstant*(radius V)^(-holder))))
    {C:Set Site} (sub:C⊆roundTiles D.toDiskMap s)
    (w:Config) (safe:w∉D.dualTipBad z cut out) :
    let O:=openSites w
    (across ((O\C)∩V) (D.arcTiles 0 (z 0)) (D.arcTiles (z 1) (z 2)) →
      D.whiteWire z (O\C)) ∧ (across ((O\C)ᶜ∩V) (D.arcTiles (z 0) (z 1)) (D.arcTiles (z 2) (2*π)) →
      D.blackWire z (Oᶜ∪C)) := by
  let O := openSites w
  have a0 : 0≤z 0 := gp.le.trans first
  have ab : z 0≤z 1 := by linarith only [gp,mid]
  have bc : z 1≤z 2 := by linarith only [gp,third]
  have ct : z 2≤2*π := by linarith only [gp,last]
  have eq : (O\C)ᶜ=Oᶜ∪C := by ext u; change ¬(u∈O ∧ u∉C) ↔ (u∉O ∨ u∈C); tauto
  constructor
  · intro hit
    have stay : (O\C)∩(roundTiles D.toDiskMap s)ᶜ⊆openSites w := fun _ h=>h.1.1
    have gtip : w∉⋃ i:Fin 4,arm V (D.tipDist (ends4 0 (z 0) (z 1) (z 2) i)) cut out :=
      fun q => safe (.inl q)
    exact (D.painted_arc_trim gp le_rfl a0 bc ct mid (by simpa only [add_zero] using last)
      mesh ep fine low small room deep stay gtip).mp hit
  · intro hit
    rw [eq] at hit
    have stay : (Oᶜ∪C)∩(roundTiles D.toDiskMap s)ᶜ⊆openSites (flipColors w) := by
      rw [spin_flip_open]; exact fun _ h=>h.1.resolve_right (fun k => h.2 (sub k))
    have gtip : flipColors w∉⋃ i:Fin 4,arm V (D.tipDist (ends4 (z 0) (z 1) (z 2) (2*π) i)) cut out :=
      fun q => safe (.inr q)
    exact (D.painted_arc_trim gp a0 ab ct le_rfl third (by linarith only [first])
      mesh ep fine low small room deep stay gtip).mp hit
#print axioms subcore_wire_trim
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed



