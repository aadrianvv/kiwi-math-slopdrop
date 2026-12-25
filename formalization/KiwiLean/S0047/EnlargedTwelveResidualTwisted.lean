import KiwiLean.S0047.EnlargedTwelveResidualCuts
import KiwiLean.S0047.EnlargedTwelveResidualRows
import KiwiLean.S0047.EnlargedLowTarget

/-! Three exceptional diagrams at radius nineteen. The parity column
would leave only ten columns for a colour of demand eleven. Instead
use the twisted allocation on rows, with all nineteen short units on
rows six through ten. -/
namespace KiwiLean.S0047.TwelveResidual
open ShortTail

def loadCheck : List ℕ → List ℕ → Bool
  | [], [] => true
  | x::xs, y::ys => decide (x ≤ y) && loadCheck xs ys
  | _, _ => false

theorem load_sound : ∀ {xs ys}, loadCheck xs ys = true → Fits xs ys
  | [], [], _ => .nil
  | _::_, _::_, h =>
    let g := Bool.and_eq_true_iff.mp h
    .cons (of_decide_eq_true g.1) (load_sound g.2)

def twistedCuts (res : List ℕ) (a k : ℕ) : Prop :=
  let t := a+k
  bound (Demand.marked 12 19) [11,10,10,10] a +
    bound (Demand.other 12) [10,5,4,4,4,4,3,3,3,3,2,2,2] k ≤
      min t (11-6) + min t 11 + min t 11 + min t 11 + min k (11-19%2) +
      (res.map (min t)).sum

instance (res : List ℕ) (a k : ℕ) : Decidable (twistedCuts res a k) := by
  unfold twistedCuts
  infer_instance

def twistedData (μ : YoungDiagram) : Prop :=
  ∃ l ys : List ℕ, μ.rowLens = 11::11::11::11::11::l ∧
    Fits ys (l.map (min 4)) ∧ ys.sum = 19 ∧ (∀ i ∈ ys, i ≤ 4) ∧
    ∀ a k, a ≤ 4 → k ≤ (Demand.other 12).length → twistedCuts (remain l ys) a k

private def twistedLoad (l : List ℕ) := [4,4,4,4,3] ++ List.replicate (l.length-5) 0

private def twistedCheck (w : List ℕ) : Prop :=
  let l := w.drop 5
  let ys := twistedLoad l
  w = 11::11::11::11::11::l ∧ loadCheck ys (l.map (min 4)) = true ∧
    ys.sum = 19 ∧ (∀ i ∈ ys, i ≤ 4) ∧
    ∀ a : Fin 5, ∀ k : Fin ((Demand.other 12).length+1), twistedCuts (remain l ys) a k

private instance (w : List ℕ) : Decidable (twistedCheck w) := by
  unfold twistedCheck
  infer_instance

set_option maxHeartbeats 1000000 in
private theorem twisted_table : ∀ h ∈ residualHeaders, h.1 = 19 →
    let (_,a,b,c,q) := h
    twistedCheck (fromColumns [a,b,c,q,10,10,10,10,10,10,10]) := by
  decide +kernel

theorem twisted_rigid (μ : YoungDiagram) (H : rigidShape 19 μ) : twistedData μ := by
  obtain ⟨a,b,c,q,mem,cols⟩ := H
  have K : twistedCheck μ.rowLens := by
    rw [literal_rows μ cols]
    exact twisted_table _ mem rfl
  obtain ⟨R,F,S,U,T⟩ := K
  exact ⟨_,_,R,load_sound F,S,U,fun a k ha hk => T ⟨a,by omega⟩ ⟨k,by omega⟩⟩

#print axioms twisted_rigid
end KiwiLean.S0047.TwelveResidual
