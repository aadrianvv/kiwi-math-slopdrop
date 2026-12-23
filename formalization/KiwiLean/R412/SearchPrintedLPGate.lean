import KiwiLean.R412.SearchNormalizedLPInput
import KiwiLean.R412.SearchTapeLPInput
import KiwiLean.R412.SearchTapeFiniteGate
import KiwiLean.R412.SearchOracleEquivalence

/-! Initial gate on fully materialized rows of signed, not necessarily
reduced fractions. Every occurrence has its own chronological finite index.
The postcondition is feasibility of the values that the printed cells
actually encode, not of an externally supplied answer. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

def HoldsLineDeck (ps : List RawLine) (P : System (Fin ps.length) m) :=
  ∀i,(ps.get i).rhs.read=P.rhs i ∧
    (ps.get i).cells.map Fraction.read=(List.finRange m).map (P.row i)

private def normalized (m : ℕ) (r : RawLine) : Inequality m :=
  ⟨(normLine m r).1.1,(normLine m r).1.2⟩

private theorem admitRows_repr (rows : List RawLine) :
    (admitRows m rows).1=(List.finRange rows.length).map (fun i=>(i,normalized m (rows.get i))) := by
  simp only [admitRows,gather_rows,normDeck_value,List.map_map,Function.comp_def,normalized]

theorem admitRows_names (rows : List RawLine) :
    (admitRows m rows).1.map Prod.fst=List.finRange rows.length := by
  simp [admitRows_repr,List.map_map,Function.comp_def]

private theorem atPrinted (l : List Fraction) (q : Fin m→ℚ) (h : l.map Fraction.read=(List.finRange m).map q) (j : Fin m) :
    (walkAt zeroTape l j).1.read=q j := by
  have E : l.length=m := by simpa only [List.length_map,List.length_finRange] using congrArg List.length h
  have B : j.val<l.length := E ▸ j.isLt
  rw [walkAt_read _ _ _ B]
  calc (l[j.val]).read=(l.map Fraction.read)[j.val]'(by simpa using B) := by simp
       _=((List.finRange m).map q)[j.val]'(by simp) := by simp only [h]
       _=q j := by simp

theorem admitRows_present (ps : List RawLine) (P : System (Fin ps.length) m) (H : HoldsLineDeck ps P) :
    HoldsRows P (admitRows m ps).1 ∧ inputOK (admitRows m ps).1 := by
  have C (i : Fin ps.length) :
      CertifiedTape (normalized m (ps.get i)).rhs ∧ (normalized m (ps.get i)).row.ok ∧
      (normalized m (ps.get i)).rhs.read=P.rhs i ∧ (normalized m (ps.get i)).row.point=P.row i := by
    refine ⟨certified_pack _,fun j=>(normLine_cells _ _ j).2.1, (pack_read _).trans (H i).1,?_⟩
    funext j
    exact (normLine_cells _ _ j).2.2.2.trans (atPrinted _ _ (H i).2 j)
  constructor
  · intro p hp; rw [admitRows_repr,List.mem_map] at hp
    obtain ⟨i,_,rfl⟩:=hp
    exact ⟨(C i).2.2.1,(C i).2.2.2,(C i).1.1⟩
  intro p hp; rw [admitRows_repr,List.mem_map] at hp
  obtain ⟨i,_,rfl⟩:=hp; exact ⟨(C i).1,(C i).2.1⟩

def admitBill (m r l w : ℕ) := deckCap m r l w+(1+r*(3+3))+3

theorem admitRows_fee (ps : List RawLine) (l w : ℕ) (W : 1≤w) (H : ∀z∈ps,z.cells.length≤l ∧ z.Fits w) :
    (admitRows m ps).2≤admitBill m ps.length l w := by
  let v:=normDeck m ps
  let f (p : Fin ps.length×(Fraction×TapeRow m)):=((p.1,(⟨p.2.1,p.2.2⟩:Inequality m)),3)
  have L : v.1.length=ps.length := by simp [v,normDeck_value]
  have C:=gather_cost f v.1 3 (fun _ _=>le_rfl)
  rw [L] at C
  exact Nat.add_le_add_right (Nat.add_le_add (normDeck_fee m l w ps W H) C) 3

def firstScreen (m s : ℕ) (ps : List RawLine) :=
  let a:=admitRows m ps;let v:=binaryGate a.1 s
  (v.1,a.2+v.2+3)

attribute [local irreducible] admitRows binaryGate digitalBill
set_option maxRecDepth 3500 in
theorem firstScreen_spec (ps : List RawLine) (P : System (Fin ps.length) m)
    (s l w : ℕ) (H : HoldsLineDeck ps P) (B : P.bits s) (box : P.box)
    (W : 1≤w) (F : ∀z∈ps,z.cells.length≤l ∧ z.Fits w) :
    ((firstScreen m s ps).1=true ↔ ∃x,P.feasible x) ∧
    (firstScreen m s ps).2≤admitBill m ps.length l w+digitalBill m ps.length ps.length s (2*(ps.length+m+1)+5)+3 := by
  let a:=admitRows m ps
  obtain ⟨D,O⟩:=admitRows_present ps P H
  have N : a.1.map Prod.fst=List.finRange ps.length := admitRows_names ps
  have L : a.1.length=ps.length := by simpa using congrArg List.length N
  have Z:=finiteGate_correct P a.1 D O (fun j=>N ▸ List.mem_finRange j) s B box
  refine ⟨Z.1,?_⟩
  change a.2+(binaryGate a.1 s).2+3≤_
  have q:a.2≤admitBill m ps.length l w:=admitRows_fee (m:=m) ps l w W F
  have rc : (binaryGate a.1 s).2≤digitalBill m ps.length ps.length s (2*(ps.length+m+1)+5):=
    Z.2.trans_eq (congrArg (fun j:ℕ=>digitalBill m j ps.length s (2*(ps.length+m+1)+5)) L)
  exact Nat.add_le_add_right (Nat.add_le_add q rc) 3

#print axioms admitRows_present
#print axioms admitRows_fee
#print axioms firstScreen_spec
end KiwiLean.R412.BitWork
