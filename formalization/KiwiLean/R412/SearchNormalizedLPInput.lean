import KiwiLean.R412.SearchTapeArray
import KiwiLean.R412.SearchTapePackBound

/-! Materialize every signed LP cell as a genuinely reduced binary fraction.
Input rows need not already be reduced: costs use the printed bit lengths
before gcd. The source ordinal is the occurrence in the list, not a row ID:
equal constraint labels at different positions remain distinct. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

structure RawLine where
  rhs : Fraction
  cells : List Fraction

def emptyLine : RawLine := ⟨zeroTape,[]⟩

def packCell (a : RawLine) (j : ℕ) :=
  let v:=walkAt zeroTape a.cells j
  let z:=pack v.1
  (z.1,v.2+z.2+3)

def normLine (m : ℕ) (a : RawLine) :=
  let y:=pack a.rhs
  let x:=tabulate (m:=m) (fun j=>packCell a j)
  ((y.1,x.1),y.2+x.2+3)

def lineCap (m l w : ℕ) :=
  invBill w+(1+m*((2*l+2+invBill w+3)+3)+(m+1)*(m+2)+3)+3

def RawLine.Fits (w : ℕ) (a : RawLine) := a.rhs.width≤w ∧ ∀z∈a.cells,z.width≤w

private theorem walk_bound {α : Type} (f : α→Prop) (d : α) (l : List α) (j : ℕ)
    (F : f d) (L : ∀z∈l,f z) : f (walkAt d l j).1 := by
  induction l generalizing j with
  | nil=>exact F
  | cons a t ih=>
    cases j with
    | zero=>exact L a List.mem_cons_self
    | succ j=>exact ih j (fun z hz=>L z (List.mem_cons_of_mem _ hz))

theorem normLine_cells (a : RawLine) (m : ℕ) (j : Fin m) :
    CertifiedTape (normLine m a).1.1 ∧ CertifiedTape ((normLine m a).1.2.fetch j).1 ∧
    (normLine m a).1.1.read=a.rhs.read ∧ (normLine m a).1.2.point j=(walkAt zeroTape a.cells j).1.read := by
  change CertifiedTape (pack a.rhs).1 ∧ CertifiedTape ((tabulate _).1.fetch j).1 ∧
    (pack a.rhs).1.read=a.rhs.read ∧ ((tabulate _).1.fetch j).1.read=_
  rw [fetch_tabulate]; exact ⟨certified_pack _,certified_pack _,pack_read _,pack_read _⟩

theorem normLine_fee (a : RawLine) (m l w : ℕ) (L : a.cells.length≤l) (W : 1≤w) (h : a.Fits w) :
    (normLine m a).2≤lineCap m l w := by
  have H (j : Fin m) : (packCell a j).2≤2*l+2+invBill w+3 := by
    let x:=walkAt zeroTape a.cells j
    have X : x.1.width≤w := walk_bound (fun z : Fraction=>z.width≤w) zeroTape a.cells j
      (zeroTape_ok.2.2 ▸ W) h.2
    have C : x.2≤2*l+2 := (walkAt_cost _ _ _).trans (by omega)
    exact Nat.add_le_add_right (Nat.add_le_add C (pack_charge _ _ X)) 3
  have F:=tabulate_work (m:=m) (fun j=>packCell a j) _ H
  exact Nat.add_le_add_right (Nat.add_le_add (pack_charge _ _ h.1) F) 3

def normDeck (m : ℕ) (rows : List RawLine) :=
  let cell (i : Fin rows.length) :=
    let v:=walkAt emptyLine rows i
    let t:=normLine m v.1
    ((i,t.1),v.2+t.2+3)
  let a:=gather cell (List.finRange rows.length)
  (a.1,a.2+(rows.length+1)*(rows.length+2)+3)

def deckCap (m r l w : ℕ) :=
  1+r*((2*r+2+lineCap m l w+3)+3)+(r+1)*(r+2)+3

theorem normDeck_value (m : ℕ) (rows : List RawLine) :
    (normDeck m rows).1=(List.finRange rows.length).map (fun i=>(i,(normLine m (rows.get i)).1)) := by
  rw [normDeck,gather_rows]; apply List.map_congr_left
  intro i _; dsimp only; rw [walkAt_read _ _ _ i.isLt]; rfl

theorem normDeck_fee (m l w : ℕ) (rows : List RawLine) (W : 1≤w)
    (H : ∀z∈rows,z.cells.length≤l ∧ z.Fits w) :
    (normDeck m rows).2≤deckCap m rows.length l w := by
  let f (i : Fin rows.length) :=
    let v:=walkAt emptyLine rows i
    let t:=normLine m v.1
    ((i,t.1),v.2+t.2+3)
  have C (i : Fin rows.length) : (f i).2≤2*rows.length+2+lineCap m l w+3 := by
    let x:=walkAt emptyLine rows i
    have e : x.1=rows.get i := walkAt_read _ _ _ i.isLt
    have z:=H _ (List.get_mem rows i)
    have t : (normLine m x.1).2≤lineCap m l w := e ▸ normLine_fee _ _ _ _ z.1 W z.2
    exact Nat.add_le_add_right (Nat.add_le_add (walkAt_cost _ _ _) t) 3
  have B:=gather_cost f (List.finRange rows.length) _ (fun i _=>C i)
  rw [List.length_finRange] at B
  exact Nat.add_le_add_right (Nat.add_le_add_right B _) 3

#print axioms normLine_cells
#print axioms normDeck_value
#print axioms normDeck_fee
end KiwiLean.R412.BitWork
