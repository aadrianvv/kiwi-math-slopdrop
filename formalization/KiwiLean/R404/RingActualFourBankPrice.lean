import KiwiLean.R404.RingFourContactDefs
import KiwiLean.R404.RingPhysicalDoubleWire
import KiwiLean.R404.RingActualPlainArms
import KiwiLean.R404.RingEightTipPrice
import KiwiLean.R404.RingDualMeshWindows
import KiwiLean.R404.RingEndpointCharge
/-! # Removing every hole/recolored test from the marked switch numerator
Uniformly over all large domains and separated banks, even after intersecting
with an arbitrary other event on the same fair sample, the switched price is
the price of four ordinary whole-board shoulder connections up to o(1). -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.RimRead KiwiLean.R404.RingTransfer
theorem true_switch_four_contacts {V:Set Site} (dom:Domain V) (D:Pointed V) (z:Triple) {g e cut out s:ℝ}
    (gp:0<g) (first:g≤z 0) (mid:g≤z 1-z 0) (third:g≤z 2-z 1) (last:g≤2*π-z 2)
    (mesh:D.Mesh e) (ep:0<e) (fine:9*e≤cut) (low:out+e≤g/8)
    (small:10*s<1) (room:10*s+tileConstant*(radius V)^(-holder)<1)
    (deep:out≤1-(10*s+2*(tileConstant*(radius V)^(-holder))))
    (w:Config) (safe:w∉D.dualTipBad z cut out) :
    w∈switchEvent (D.quad dom z) (roundTiles D.toDiskMap s) ↔
      D.fourBankContacts z (roundTiles D.toDiskMap s) w := by
  let C:=roundTiles D.toDiskMap s
  have p : openSites (paint C true w)=openSites w∪C := by
    ext x; by_cases q:x∈C <;> simp [openSites,paint,q]
  have n : openSites (paint C false w)=openSites w\C := by
    ext x; by_cases q:x∈C <;> simp [openSites,paint,q]
  have wire := D.true_two_wires z gp first mid third last mesh ep fine low small room deep w safe
  have four := D.round_wires_are_four_contacts z small room (openSites w)
  change (across (openSites (paint C true w)∩V) _ _ ∧ ¬across (openSites (paint C false w)∩V) _ _) ↔ _
  obtain ⟨src,dst⟩:=D.quad_banks dom z
  rw [p,n,src,dst]
  exact wire.trans four
theorem uniform_four_bank_prices (rings:RingGap) {g tol:ℝ} (gp:0<g) (tn:0<tol) :
    ∃ M:ℝ,∀{V:Set Site},∀(dom:Domain V),M≤radius V → ∀(D:Pointed V) (z:Triple),
    g≤z 0 → g≤z 1-z 0 → g≤z 2-z 1 → g≤2*π-z 2 → ∀{s:ℝ},10*s≤1/4 → ∀G:Set Config,
    |(siteLaw critical).real (G∩switchEvent (D.quad dom z) (roundTiles D.toDiskMap s)) -
      (siteLaw critical).real (G∩{w|D.fourBankContacts z (roundTiles D.toDiskMap s) w})|<tol := by
  obtain ⟨cut,A,cp,arms⟩:=small_tip_arms rings (portRadius_pos gp) (min_le_right ..)
    (div_pos (half_pos tn) eight_pos)
  obtain ⟨B,mesh⟩:=large_dual_mesh (C:=tileConstant) gp cp holder_pos
  refine ⟨max A B,?_⟩
  intro V dom vm D z f m t l s thin G
  obtain ⟨big,large⟩:=max_le_iff.mp vm
  obtain ⟨fine,low,room⟩:=mesh (radius V) large
  obtain ⟨rm,dp⟩:=room s thin
  have ep : 0<tileConstant*(radius V)^(-holder) :=
    mul_pos tileConstant_pos (Real.rpow_pos_of_pos D.pos _)
  have half : 10*s<1 := thin.trans_lt quarter_lt_one
  have bound := eight_tip_price dom.1
    (fun i=>D.tipDist (ends4 0 (z 0) (z 1) (z 2) i))
    (fun i=>D.tipDist (ends4 (z 0) (z 1) (z 2) (2*π) i))
    tn (fun i=>arms dom big D _) (fun i=>arms dom big D _)
  apply (conditioned_panel_error (siteLaw critical) (B:=D.dualTipBad z cut (portRadius g)) ?_).trans_lt bound
  intro w safe
  exact D.true_switch_four_contacts dom z gp f m t l D.toDiskMap.power_mesh ep fine low half rm dp w safe
#print axioms uniform_four_bank_prices
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed

