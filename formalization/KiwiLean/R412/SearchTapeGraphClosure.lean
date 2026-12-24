import KiwiLean.R412.SearchTapeEveryFieldCost
import KiwiLean.R412.SearchTapePhysicalExit
import KiwiLean.R412.SearchTapeBarePageLaws
import KiwiLean.R412.SearchTapeAllArchiveWidths
import KiwiLean.R412.SearchTapeGraphHistory
import KiwiLean.R412.GuessApproximation
/-! Final physical-program composition. `GraphClaim` concerns the
actual retained state, raw adjacency square, flat fair tape, signed
path/length output and sum of its live bit charges. Static computation
occurs once, before the random experiment, even if it immediately
stops on the first sweep. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
open scoped Classical
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
variable {V E:Type} [Fintype V] [Fintype E] [DecidableEq E] [Nonempty E]
theorem physical_closure (H:Diagram V E) (hh:H.Whole):∃K:ℕ,GraphClaim H K:=by
  exact physical_exit_claim H hh (all_printed_page_claims H (hostCatalogueSize H))
    (all_fields_funded H (hostCatalogueSize H))
#print axioms physical_closure
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
