import KiwiLean.R412.SearchMetadataLawOnRecord
/-! Transfer over the real printed list, not an ideal chosen candidate. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
attribute [local irreducible] fixedNamePower PriceCase.put acceptedLP program Shape.prepareRow bareCode
set_option backward.isDefEq.respectTransparency true
theorem originalClaims_of_cases (law:CaseLaws H h):OriginalClaims H h:=by
  intro n bits L len hn con v present m raw yes
  have Z:=bareCode_payload_contract (h:=h) H (lawQuery (h:=h) H)
    (fun a sc host W=>lawQuery_at law a sc host W) n bits L len hn con v present (m,raw) yes
  exact Z bits (tapeCells_eq n bits).symm
#print axioms originalClaims_of_cases
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
