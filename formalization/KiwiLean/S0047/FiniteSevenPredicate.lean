import KiwiLean.S0047.FiniteSevenBand
import KiwiLean.S0047.FiniteTwistTable26
import KiwiLean.S0047.PackedEnumeration

/-! Small annotated column allocations. The checking predicates
compute with lists, and the soundness argument recovers the actual
diagrams, including the precise row lengths for the cyclic guard. -/
namespace KiwiLean.S0047.FiniteCore.Seven
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Adaptive Marked YoungDiagram ColumnLR ShortTail Twist Shape
set_option maxHeartbeats 300000

def see (l : List ℕ) (i : ℕ) := l.countP (fun n => decide (i < n))

def profile (l : List ℕ) (h : ℕ) := (List.range h).map (see l)

def Peak (l : List ℕ) (h : ℕ) : Prop := h ∈ l ∧ ∀ j ∈ l, j ≤ h

instance (l : List ℕ) (h : ℕ) : Decidable (Peak l h) := by unfold Peak;infer_instance

abbrev Hint := ℕ × ℕ × List (ℕ×ℕ)

def total (L : List (ℕ×ℕ)) := L.map (fun p=>p.1+p.2)

def Check (r : ℕ) (rows : List ℕ) (d h : ℕ) (L : List (ℕ×ℕ)) : Prop :=
  let a := L.map Prod.fst
  let b := L.map Prod.snd
  let c := total L
  d ≤ 3 ∧ 0 < d ∧ Peak c rows.length ∧ profile c rows.length = rows ∧
  Peak a h ∧ 0 < see a 2 ∧ 2 ≤ see a 0 ∧ (2 ≤ see a 1 ∨ see a 0 ≠ 5) ∧
  profile a h ∉ BaseCert.Five.exceptions ∧
  b = (d+2*r)::b.tail ∧ d+b.tail.sum = 13 ∧ ∀ i ∈ b.tail, i ≤ d

instance (r : ℕ) (rows : List ℕ) (d h : ℕ) (L : List (ℕ×ℕ)) :
    Decidable (Check r rows d h L) := by unfold Check;dsimp only;infer_instance

def suffixes (n x y : ℕ) :=
  (quickPartitionRows (n-x-y) y).filter (fun l => 5 ≤ l.length)

def scan (p : List ℕ → Hint → Bool) : List (List ℕ) → List Hint → Bool
  | [], _ => true
  | _::_, [] => false
  | l::ls, h::hs => p l h && scan p ls hs

def rank1 (x y : ℕ) (l : List ℕ) : Bool :=
  match l with
  | z::zs => (List.range x).all fun t => decide (exactCutBound table30.split.ds t ≤
      min t (x-3)+min t y+min t (z-1)+(zs.map (min t)).sum)
  | _ => false

def pass (x y : ℕ) (l : List ℕ) (q : Hint) : Bool :=
  if q.1 = 0 then rank1 x y l else decide (Check 1 (x::y::l) q.1 q.2.1 q.2.2)

def checked (x y : ℕ) (hs : List Hint) := scan (pass x y) (suffixes 30 x y) hs

end
end KiwiLean.S0047.FiniteCore.Seven
