import KiwiLean.R412.SearchMetadataVerifierBooks
import KiwiLean.R412.SearchMetadataHostShelf
/-! An actual pre-input host advice table, shared between all scripts
having the same shape. Missing placements are rejected without default
host vertices. Paid lookup occurs only once per accepted page. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 320000
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive
open scoped Classical
noncomputable section
variable {V E:Type} [Fintype V] [Fintype E] {h:ℕ} (H:Diagram V E)
structure VerifierTile (b:Shape h) where
  place:Placement H b
  desk:VerifierBooks place
def freezeVerifier {b:Shape h} (p:Placement H b): VerifierTile H b:=⟨p,verifierBooks p⟩
def verifierStock (h:ℕ):List ((b:Shape h)×Option (VerifierTile H b)) :=
  Finset.univ.toList.map fun b=>⟨b,(placementBook H b).map (freezeVerifier H)⟩
def verifierAt (b:Shape h) (k:ℕ):Option (VerifierTile H b)×ℕ :=
  let v:=depScan b k (verifierStock H h);(v.1.join,v.2+4)
theorem verifierAt_exact (b:Shape h) (k:ℕ):
    (verifierAt H b k).1=(placementBook H b).map (freezeVerifier H) ∧
    (verifierAt H b k).2≤1+Fintype.card (Shape h)*(k+5)+4 := by
  have B:=depScan_on (fun q:Shape h=>(placementBook H q).map (freezeVerifier H)) Finset.univ.toList
    b k (Finset.mem_toList.mpr (Finset.mem_univ _))
  have L:(verifierStock H h).length=Fintype.card (Shape h):=by simp only [verifierStock,List.length_map,Finset.length_toList,Finset.card_univ]
  have F:=depScan_fee (verifierStock H h) b k;rw [L] at F
  exact ⟨congrArg Option.join B,Nat.add_le_add_right F 4⟩
theorem verifierAt_present (b:Shape h) (k:ℕ) (p:Placement H b) (P:placementBook H b=some p):
    (verifierAt H b k).1=some (freezeVerifier H p):=by rw [(verifierAt_exact H b k).1,P];rfl
#print axioms verifierAt_exact
#print axioms verifierAt_present
end
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
