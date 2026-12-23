import KiwiLean.R412.SearchMetadataClaimsFromRun
import KiwiLean.R412.SearchMetadataSavedRoll
/-! Bind an actual page and a code symbolically before specializing the incidence
and axis books. The number-of-words certificate never normalizes an LP alphabet. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
attribute [local irreducible] Fintype.card CodeView PageMeta.tryPositive PageMeta.storedSubmit
theorem page_signed_roll {X F:Type} {b:ℕ} (bits:Word)(m:PageMeta H z s)(raw:List RawLine) (C:Code (Fin n) H)
    (ix:(C.X⊕C.Z)≃X)(ie:C.split.Gap≃F)(size:m.regs.fairBits=b)(roll:CoinField b≃C.Tape)
    (paid:CoinField m.regs.fairBits≃C.Tape)(save:paid=(alignCoins size).trans roll)
    (control:∀v:CoinField b,offerView n (m.tryPositive raw (List.ofFn v) (m.storedSubmit bits)).1=CodeView C ix ie (flatAdj bits) (roll v))
    (v:CoinField m.regs.fairBits):
    offerView n (m.tryPositive raw (List.ofFn v) (m.storedSubmit bits)).1=CodeView C ix ie (flatAdj bits) (paid v):=by
  let src:=fun w:Word=>offerView n (m.tryPositive raw w (m.storedSubmit bits)).1
  let dst:=CodeView C ix ie (flatAdj bits)
  exact play_saved_roll size roll paid save src dst control v

theorem claims_from_original_count {X F:Type} [Fintype X] [DecidableEq X] {b:ℕ}
    (bits:Word)(m:PageMeta H z s)(raw:List RawLine) (C:Code (Fin n) H)
    (ix:(C.X⊕C.Z)≃X)(ie:C.split.Gap≃F)(size:m.regs.fairBits=b)(roll:CoinField b≃C.Tape)
    (control:∀v:CoinField b,offerView n (m.tryPositive raw (List.ofFn v) (m.storedSubmit bits)).1=CodeView C ix ie (flatAdj bits) (roll v)):
    PageClaims bits m raw C:=by
  let paid:CoinField m.regs.fairBits≃C.Tape:=(alignCoins size).trans roll
  exact pageClaims_of_pointwise bits m raw C ix ie paid (page_signed_roll bits m raw C ix ie size roll paid rfl control)
#print axioms page_signed_roll
#print axioms claims_from_original_count
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
