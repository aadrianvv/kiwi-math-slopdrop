import KiwiLean.R412.SearchTapeAllFieldFees
import KiwiLean.R412.SearchTerminalAllSendFees
import KiwiLean.R412.SearchTapeGraphClaim
/-! Unconditional measured cost of every physical search record, including false and absent guesses. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
variable {V E:Type} [Fintype V] [Fintype E]
theorem all_fields_funded (H:Diagram V E) (h:ℕ):PhysicalFieldFees H h:=by
  obtain ⟨J,cost⟩:=all_terminal_send_fees H h
  exact all_field_fees (H:=H) h J cost
#print axioms all_fields_funded
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
