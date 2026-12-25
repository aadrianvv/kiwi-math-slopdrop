import KiwiLean.R404.RingFourPlainContacts
import KiwiLean.R404.RingDoubleWireLocal
import KiwiLean.R404.RingRoundTileNetwork
import KiwiLean.R404.RingInnerOuterSeparation
/-! # Exact four unpainted port-to-core events on an arbitrary marked rough board
Every arm stays in the WHOLE original board, not a punctured board, except
for the harmless option of stopping early on reaching the central shoulder.
There is no pairwise independence, extra disjointness or interior landing
order hypothesis. The cyclic order of the four OUTER banks is retained. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
open Set Metric MeasureTheory Real Cardy Boundary KiwiLean.R404.Triangular
open KiwiLean.R404.Triangular.PivotalAngle KiwiLean.R404.Triangular.RimRead
theorem round_wires_are_four_contacts {V:Set Site} (D:Pointed V) (z:Triple) {s:ℝ}
    (sm:10*s<1) (room:10*s+tileConstant*(radius V)^(-holder)<1) (O:Set Site) :
    let C:=roundTiles D.toDiskMap s
    let P:=D.openArcBank 0 (z 0); let Q:=D.openArcBank (z 1) (z 2)
    let A:=D.openArcBank (z 0) (z 1); let B:=D.openArcBank (z 2) (2*π)
    (across ((O∪C)∩V) P Q ∧ across ((Oᶜ∪C)∩V) A B) ↔
      (across (O∩V) P (shore C) ∧ across (O∩V) Q (shore C)) ∧
      (across (Oᶜ∩V) A (shore C) ∧ across (Oᶜ∩V) B (shore C)) := by
  let C := roundTiles D.toDiskMap s
  have cv : C⊆V := roundTiles_sub D.toDiskMap sm
  have eq (W:Set Site) : (W∪C)∩V=(W∩V)∪C := by
    ext x; exact ⟨fun h => h.1.elim (fun q => .inl ⟨q,h.2⟩) Or.inr,
      fun h => h.elim (fun q => ⟨.inl q.1,q.2⟩) (fun q => ⟨.inr q,cv q⟩)⟩
  have off (a b:ℝ) : Disjoint C (D.openArcBank a b) := by
    apply disjoint_left.mpr
    rintro x h ⟨y,e,_⟩
    exact roundTiles_off_exposed D.toDiskMap sm room e h
  dsimp only
  rw [eq O,eq Oᶜ]
  apply four_plain_contacts (roundTiles_connected D.toDiskMap sm)
    (disjoint_union_right.mpr ⟨off _ _,off _ _⟩) (disjoint_union_right.mpr ⟨off _ _,off _ _⟩)
  · apply D.disjoint_raw_opposite z (fun _ h=>h.1.2) (union_subset inter_subset_right cv)
    exact disjoint_left.mpr (fun _ a b => b.elim (fun v => v.1 a.1.1) a.2)
  apply D.disjoint_raw_opposite z (union_subset inter_subset_right cv) (fun _ h=>h.1.2)
  exact disjoint_left.mpr (fun _ a b => a.elim (fun v => b.1.1 v.1) b.2)
#print axioms round_wires_are_four_contacts
end KiwiLean.R398.Arm.Transform.Stop.Peel.Pointed
