import KiwiLean.R412.SearchTapeReportStore
import KiwiLean.R412.SearchTapeCarrierNames
import KiwiLean.R412.GuardTape
/-! Paid publisher signatures and erased finite-field reindexing depend
only on the stored report schema, not the optimization algorithm. -/
set_option autoImplicit false
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {X E A:Type} {M l M' l':ℕ}
abbrev Sender (X E A:Type) (M l:ℕ):=ReportStore X E→List (Fin (l+4)×SplitRows X M)→Guarded A×ℕ
/-- A terminal closure is reindexed only across the physical count of
colour keys and height tags. There is no decoding by a chosen enum. -/
def senderAt (f:Sender X E A M l) (a:M=M') (b:l=l'):Sender X E A M' l':=a ▸ b ▸ f
theorem senderAt_heq (f:Sender X E A M l) (a:M=M') (b:l=l'):HEq f (senderAt f a b):=by
  subst M';subst l';rfl
#print axioms senderAt_heq
end KiwiLean.R412.BitWork
