import KiwiLean.S0047.FiniteTenTable
import KiwiLean.S0047.SparseMN
import KiwiLean.S0047.HookData
/-! Thin imports for kernel evaluation of bounded-degree character certificates.
Soundness in the genuine Specht representation is proved once in CompactSmallCharSound. -/
namespace KiwiLean.S0047
open Finset
abbrev CompactRowEval := List ℕ → List ℕ → ℤ
def compactStep (N:ℕ) (F:CompactRowEval) (u c:List ℕ):ℤ :=
  if c.sum ≤ N then F u c else match c with
    | [] => if u=[] then 1 else 0
    | _::s => ∑ v ∈ sparseLower u s.sum, rowRimWeight u v * F v s
def compactChar : ℕ → CompactRowEval
  | 0 => tenChar
  | j+1 => fun u c => if c=List.replicate c.sum 1 then hookRowDimension u else compactStep (10+j) (compactChar j) u c
end KiwiLean.S0047
