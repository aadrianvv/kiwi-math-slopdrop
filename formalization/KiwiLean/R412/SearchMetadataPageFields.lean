import KiwiLean.R412.SearchMetadataPageNumeric
import KiwiLean.R412.SearchMetadataPayload
/-! Bind an actual metered width input and erase the dependent source
witnesses from the emitted record. The final package contains no input
graph `G`, truth oracle, or successful embedding. Its two underlying
finite key *types* only track static Lean indexing of stored names. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 650000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open Adaptive Markers Stretch.Cone.Run Stretch Spread BitWork ForestMeter
variable {h n k:ℕ} {V E:Type} [Fintype V] [Fintype E] (H:Diagram V E)
namespace PriceCase
variable (a:PriceCase h k) (scr:a.z.2.key.Script)
variable (host:(∃p,placementBook H a.z.2.key=some p) ∧ Nonempty a.z.2.key.Cells)
    (width:ℕ) (eq:width=a.d)
theorem put_fee : (a.put H scr host width eq).2≤a.payloadAllowance+a.d+4 := by
  change (a.payloadAtWidth H scr width eq).2+width+4≤_
  rw [a.payloadAtWidth_eq H scr width eq,eq]
  exact Nat.add_le_add_right (Nat.add_le_add_right (a.payloadFor_fee H scr) a.d) 4
theorem put_polynomial (h k:ℕ) : ∃j,∀(a:PriceCase h k) (scr:a.z.2.key.Script) (host) (w:ℕ) (eq:w=a.d),
    (a.put H scr host w eq).2≤(a.n+2)^j := by
  obtain ⟨j,J⟩:=((@payloadAllowance_growth h k).add (@growD h k)).add (VisitGrowth.const 4)
  exact ⟨j,fun a scr host w eq=>(a.put_fee H scr host w eq).trans (J a)⟩
#print axioms put_polynomial
end PriceCase
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
