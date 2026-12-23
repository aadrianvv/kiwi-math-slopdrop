import KiwiLean.S0047.FiniteTenPairing
import KiwiLean.S0047.FiniteTenSmoke
namespace KiwiLean.S0047

def tenCheckRow (n : ℕ) (u : List ℕ) : Bool :=
  (quickPartitionRows n n).all fun c =>
    match c with
    | [] => tenChar u [] == (if u=[] then 1 else 0)
    | a::xs => tenChar u (a::xs) == ((quickPartitionRows xs.sum xs.sum).map fun v =>
        rowRimWeight u v * tenChar v xs).sum

theorem tenLayer_rows (n : ℕ) :
    quickMNLayer tenChar n = (quickPartitionRows n n).all (tenCheckRow n) := by rfl

def exteriorExceptionsTen : List (List ℕ) := [[10], [9,1], [8,2], List.replicate 10 1]

noncomputable def tenSectorCheck (t : List ℕ) : Bool :=
  decide (0 < quickRowNumerator 10 tenChar [4,3,2,1] t true ∧
    if t ∈ exteriorExceptionsTen then quickRowNumerator 10 tenChar [4,3,2,1] t false = 0
    else 0 < quickRowNumerator 10 tenChar [4,3,2,1] t false)

end KiwiLean.S0047
