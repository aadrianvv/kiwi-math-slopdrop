import KiwiLean.S0047.SparseMN
import KiwiLean.S0047.HookData
namespace KiwiLean.S0047
open Finset
/-- Seed-free finite character calculator. It stops at the entire identity suffix, not at each
remaining fixed point: the hook-length dimension supplies that one terminal. -/
def directRimChar (u c : List ℕ) : ℤ :=
  match c with
  | [] => if u=[] then 1 else 0
  | _::s => if c=List.replicate c.sum 1 then hookRowDimension u else
      ∑ v∈sparseLower u s.sum,rowRimWeight u v*directRimChar v s
termination_by structural c
end KiwiLean.S0047
