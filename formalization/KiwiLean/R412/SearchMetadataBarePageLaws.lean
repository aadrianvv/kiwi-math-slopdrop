import KiwiLean.R412.SearchMetadataLawOnDeck
import KiwiLean.R412.SearchMetadataClaimsOnPage
import KiwiLean.R412.SearchMetadataActualReceiptsAll
import KiwiLean.R412.SearchTapeExpectedLottery
/-! Close all three page laws for every present positive record and true input bit
string, even for geometrically false candidates. A winning page is not assumed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
set_option maxHeartbeats 320000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid Stretch.Cone.Run
open scoped Classical
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    {z:SerialCell h (Fin n)} {s:z.2.key.Script}
theorem caseLaws_of_receipts (all:AllReceipts H h):CaseLaws H h:=by
  intro a p sc inst hp word graph
  have K:=a.pointwise_winner p sc hp word (all a p sc hp word graph)
  exact a.original_page_claims p sc hp word K
theorem bare_page_claims (all:AllReceipts H h) (bits:Word) (L:SourceLaws n bits) (len:bits.length=n^2)
    (hn:2≤n)(con:(sourceGraph n bits L).Connected)(v:ActualPage H h n)
    (present:v∈(bareCode H h n bits L len hn con).1)(m:PageMeta H v.1.1 v.1.2.1)(raw:List RawLine)
    (yes:v.2=some (m,raw)):
    ∃C:Code (Fin n) H,program (H₀:=H) (flatAdj bits) (firstVertex n hn) (List.finRange n) List.mem_finRange
      (inputOf (firstVertex n hn) v.1)=some C ∧ PageClaims bits m raw C:=by
  have query:=originalClaims_of_cases (caseLaws_of_receipts all)
  exact query n bits L len hn con v present m raw yes
/-- No external continuation or winning schema in the public conclusion. -/
theorem all_printed_page_claims (H:Diagram V E) (h:ℕ):OriginalClaims H h:=
  originalClaims_of_cases (caseLaws_of_receipts (suppliedReceipts H h))
#print axioms caseLaws_of_receipts
#print axioms bare_page_claims
#print axioms all_printed_page_claims
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
