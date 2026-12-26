import KiwiLean.S0047.FiniteRimScan
import KiwiLean.S0047.FiniteSourceNorm

/-! A row scanner for the same integer character evaluations.
It can be used in both the source norm and the target pairing checks. -/
namespace KiwiLean.S0047
open OAI.Saxl

def scanEndpoint (u c : List ℕ) : ℤ :=
  if c.sum ≤ 10 then tenChar u c else
  if c = List.replicate c.sum 1 then listDimension u else
  match c with
  | [] => if u=[] then 1 else 0
  | k::s => scanRim (fun v => scanEndpoint v s) u k
termination_by structural c

theorem scan_endpoint_eq : scanEndpoint = directEndpoint := by
  funext u c
  induction c generalizing u with
  | nil => rw [scanEndpoint.eq_def,directEndpoint.eq_def]
  | cons k c ih =>
    rw [scanEndpoint.eq_def,directEndpoint.eq_def]
    simp only [scanRim_eq,ih]

def scanSourceHint (X : Multiset ℕ → ℤ) (u v : List ℕ) : Bool :=
  let x := X (rowCutType v)
  decide (x=0) || decide (x=scanEndpoint u v)

theorem scan_source_eq : scanSourceHint = sourceHint := by
  unfold scanSourceHint sourceHint
  rw [scan_endpoint_eq]

#print axioms scan_endpoint_eq
#print axioms scan_source_eq
end KiwiLean.S0047
