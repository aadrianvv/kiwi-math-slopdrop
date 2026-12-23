import KiwiLean.R412.SearchTapePageLawTypes
import KiwiLean.R412.SearchTapePagePrize
/-! Project a literal physical run to all three assertions on a stored row. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
theorem pageClaims_of_pointwise {X F:Type} [Fintype X] [DecidableEq X]
    (bits:Word) (m:PageMeta H z s) (raw:List RawLine) (C:Code (Fin n) H)
    (ix:(C.X⊕C.Z)≃X) (ie:C.split.Gap≃F) (e:CoinField m.regs.fairBits≃C.Tape)
    (eq:∀q:CoinField m.regs.fairBits,
      offerView n (m.tryPositive raw (List.ofFn q) (m.storedSubmit bits)).1=CodeView C ix ie (flatAdj bits) (e q)):
    PageClaims bits m raw C:=by
  let run:=fun q:CoinField m.regs.fairBits=>(m.tryPositive raw (List.ofFn q) (m.storedSubmit bits)).1
  exact ⟨page_retry_law C ix ie (flatAdj bits) e run eq,
    fun _ rep conn=>page_valid_law C ix ie (flatAdj bits) e run eq rep conn,
    fun _ ok=>page_win_law C ix ie (flatAdj bits) e run eq ok⟩
#print axioms pageClaims_of_pointwise
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
