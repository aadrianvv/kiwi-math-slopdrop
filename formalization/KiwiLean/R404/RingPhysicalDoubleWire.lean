import KiwiLean.R404.RingDoubleWireTrim
import KiwiLean.R404.RingMarkedMosaic
import KiwiLean.R404.RingRawOpposite
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set MeasureTheory Metric Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.RimRead
theorem true_two_wires {V:Set Site} (D:Pointed V) (z:Triple) {g e cut out s:ℝ}
    (gp:0<g) (first:g≤z 0) (mid:g≤z 1-z 0) (third:g≤z 2-z 1) (last:g≤2*π-z 2)
    (mesh:D.Mesh e) (ep:0<e) (fine:9*e≤cut) (low:out+e≤g/8)
    (small:10*s<1) (room:10*s+tileConstant*(radius V)^(-holder)<1)
    (deep:out≤1-(10*s+2*(tileConstant*(radius V)^(-holder))))
    (w:Config) (safe:w∉D.dualTipBad z cut out) :
    let O:=openSites w; let C:=roundTiles D.toDiskMap s
    (D.whiteWire z (O∪C) ∧ ¬D.whiteWire z (O\C)) ↔
      (D.whiteWire z (O∪C) ∧ D.blackWire z (Oᶜ∪C)) := by
  let O := openSites w
  let C := roundTiles D.toDiskMap s
  have eq : (O\C)ᶜ=Oᶜ∪C := by ext u; change ¬(u∈O ∧ u∉C) ↔ (u∉O ∨ u∈C); tauto
  have trim := D.double_wire_trim z gp first mid third last mesh ep fine low small room deep w safe
  have ac := D.marked_arc_alternative (gp.le.trans first)
    (sub_nonneg.mp (gp.le.trans mid)) (sub_nonneg.mp (gp.le.trans third)) (sub_nonneg.mp (gp.le.trans last)) (O\C)
  have yes : D.whiteWire z (O\C) ∨ D.blackWire z (Oᶜ∪C) := ac.imp trim.1 trim.2
  have no : D.whiteWire z (O\C) → ¬D.blackWire z (Oᶜ∪C) := fun h k => D.raw_opposite z _ h (eq.symm ▸ k)
  exact ⟨fun h => ⟨h.1,yes.resolve_left h.2⟩,fun h => ⟨h.1,fun v => no v h.2⟩⟩
#print axioms true_two_wires
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

