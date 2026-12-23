import KiwiLean.R412.SearchTapeMarkGrid
import KiwiLean.R412.SearchFiniteQSum

/-! Stored mark masses at an arbitrary rational breakpoint. The
half-open window is intentional. Every signed mass test and every sum is
performed on the tape, without an uncharged summation over label names. -/
set_option autoImplicit false
set_option maxHeartbeats 320000
namespace KiwiLean.R412.BitWork
open Threshold
variable {I α : Type}

theorem orderedSum [DecidableEq α] (l : List α) (nd : l.Nodup) (f : α→ℚ) :
    (l.map f).sum=∑x∈l.toFinset,f x := by
  induction l with
  | nil=>simp
  | cons a r ih=>
    rw [List.nodup_cons] at nd
    simp [Finset.sum_insert,nd.1,ih nd.2]

theorem sumValues_valid (f : α→Fraction×ℕ) (l : List α) (V : ∀u∈l,(f u).1.valid) :
    CertifiedTape (sumValues f l).1 ∧ (sumValues f l).1.read=(l.map (fun x=>(f x).1.read)).sum := by
  let v:=gather f l
  have H (z) (hz:z∈v.1) : z.valid := by
    rw [show v.1=l.map _ from gather_rows ..,List.mem_map] at hz
    obtain ⟨x,hx,rfl⟩:=hz;exact V x hx
  obtain ⟨F,Q⟩:=sumWire_read v.1 H
  refine ⟨F,?_⟩
  change (sumWire v.1).1.read=_
  rw [Q,show v.1=l.map _ from gather_rows ..,List.map_map];rfl

def activeWord (t : Fraction) (p : MarkRecord) :=
  let v:=leQ t p.lo;let z:=leQ t p.hi
  (if (!v.1&&z.1) then p.mass else zeroTape,v.2+z.2+4)

theorem activeWord_ok (t : Fraction) (p : MarkRecord) (T:t.valid) (P:p.ok) :
    (activeWord t p).1.valid ∧ (activeWord t p).1.read=
      (if p.lo.read<t.read ∧ t.read≤p.hi.read then p.mass.read else 0) := by
  by_cases a:t.read≤p.lo.read
  · have A:=(leQ_read T P.1).mpr a
    simp [activeWord,A,not_lt.mpr a,zeroTape_ok]
  have A:=(Bool.eq_false_iff.mpr (mt (leQ_read T P.1).mp a))
  by_cases b:t.read≤p.hi.read
  · simp [activeWord,A,(leQ_read T P.2.1).mpr b,lt_of_not_ge a,b,P.2.2]
  have B:=Bool.eq_false_iff.mpr (mt (leQ_read T P.2.1).mp b)
  simp [activeWord,A,B,b,zeroTape_ok]

theorem activeWord_bounds (t : Fraction) (p : MarkRecord) (w : ℕ) (W:1≤w) (T:t.width≤w) (P:p.fits w) :
    (activeWord t p).1.width≤w ∧ (activeWord t p).2≤2*compareFee w+4 := by
  have A:=leQ_work t p.lo T P.1;have B:=leQ_work t p.hi T P.2.1
  constructor
  · unfold activeWord;dsimp only;split
    · exact P.2.2
    exact zeroTape_ok.2.2 ▸ W
  change (leQ t p.lo).2+(leQ t p.hi).2+4≤_
  unfold compareFee;omega

def markLoad (t : Fraction) (rows : List (I×MarkRecord)) :=
  sumValues (fun p:I×MarkRecord=>activeWord t p.2) rows

theorem markLoad_read {rows : List (I×MarkRecord)} {D : Marking I ℚ} (H : MarkInputs rows D)
    (t : Fraction) (T:t.valid) :
    CertifiedTape (markLoad t rows).1 ∧ (markLoad t rows).1.read=D.load t.read := by
  classical
  let f (i:I) := if D.lo i<t.read ∧ t.read≤D.hi i then D.mass i else 0
  have A (p:I×MarkRecord) (hp:p∈rows) := activeWord_ok t p.2 T (H.records p hp).1
  have L (p:I×MarkRecord) (hp:p∈rows) : (activeWord t p.2).1.read=f p.1 := by
    rw [(A p hp).2,(H.records p hp).2.1,(H.records p hp).2.2.1,(H.records p hp).2.2.2]
  obtain ⟨V,Z⟩:=sumValues_valid (fun p:I×MarkRecord=>activeWord t p.2) rows (fun p hp=>(A p hp).1)
  have e : rows.map (fun p=>(activeWord t p.2).1.read)=(rows.map Prod.fst).map f := by
    rw [List.map_map];apply List.map_congr_left;intro p hp;exact L p hp
  have s : (rows.map Prod.fst).toFinset=D.labels := by ext i;simpa using H.labels i
  have sums:=orderedSum (rows.map Prod.fst) H.once f
  rw [s] at sums
  exact ⟨V,Z.trans ((congrArg List.sum e).trans sums)⟩

def sumVisit (L w k : ℕ) := (1+L*(k+3))+(2+L*(qUnit (sumCap L w)+3))+3

theorem markLoad_fee {rows : List (I×MarkRecord)} (t : Fraction) (w : ℕ) (W:1≤w)
    (T:t.valid ∧ t.width≤w) (P:∀p∈rows,p.2.ok ∧ p.2.fits w) :
    (markLoad t rows).1.width≤sumCap rows.length w ∧
    (markLoad t rows).2≤sumVisit rows.length w (2*compareFee w+4) := by
  have H (p:I×MarkRecord) (hp:p∈rows) := activeWord_bounds t p.2 w W T.2 (P p hp).2
  exact (sumValues_spec (fun p:I×MarkRecord=>activeWord t p.2) rows w (2*compareFee w+4) (fun p hp=>
    ⟨(activeWord_ok t p.2 T.1 (P p hp).1).1,H p hp⟩)).2

#print axioms markLoad_read
#print axioms markLoad_fee
end KiwiLean.R412.BitWork
