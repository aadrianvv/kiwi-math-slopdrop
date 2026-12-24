import KiwiLean.R412.SearchTapePackBound
import KiwiLean.R412.SearchTapeAffine

/-! Charges for all the intermediate arrays of a relaxation iteration.
The three scalar constants are emitted by binary increment and reduction.
Their integer denominators are polynomials in the dimensions; no bound
on a denominator of the optimized point is assumed to be polynomial
as a *number*. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

theorem delta_width (x y : TapeRow m) {w : ℕ} (X : RowsFit x w) (Y : RowsFit y w) :
    RowsFit (deltaRow x y).1 (3*w+2) := by
  intro i; unfold deltaRow; rw [fetch_tabulate]; exact raw_sum_width (X i) (Y i)

theorem weighted_width (t : Fraction) (x : TapeRow m) {w : ℕ} (T : t.width≤w) (X : RowsFit x w) :
    RowsFit (weightRow t x).1 (3*w+1) := by
  intro i; unfold weightRow; rw [fetch_tabulate]; exact raw_prod_width T (X i)

theorem RowsFit.raise {x : TapeRow m} {a b : ℕ} (H : RowsFit x a) (h : a≤b) : RowsFit x b := fun i=>(H i).trans h

def moveBill (m w : ℕ) :=
  let u:=3*w+2; let v:=3*u+1
  crossBill m w+crossBill m u+(1+m*(4*m+qUnit v+10)+(m+1)*(m+2)+3)+4

theorem moveWords_work (x v : TapeRow m) (t : Fraction) (w : ℕ) (X : RowsFit x w)
    (V : RowsFit v w) (T : t.width≤w) : (moveWords x v t).2≤moveBill m w := by
  let a:=deltaRow v x; let b:=weightRow t a.1
  let u:=3*w+2; let q:=3*u+1
  have du : RowsFit a.1 u := delta_width _ _ V X
  have VW : t.width≤u := T.trans (by dsimp only [u]; omega)
  have bw : RowsFit b.1 q := weighted_width _ _ VW du
  have X' : RowsFit x q := X.raise (by dsimp only [q,u]; omega)
  have A:=deltaRow_work v x w V X; have B:=weightRow_work t a.1 u VW du
  have C:=addRow_work x b.1 q (fun i=>⟨X' i,bw i⟩)
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add A B) C) 4

def targetBill (m w : ℕ) := crossBill m w+crossBill m (3*w+1)+3

theorem shiftWords_work (x a : TapeRow m) (t : Fraction) (w : ℕ) (X : RowsFit x w)
    (A : RowsFit a w) (T : t.width≤w) : (shiftWords x a t).2≤targetBill m w := by
  let v:=weightRow t a
  exact Nat.add_le_add_right (Nat.add_le_add (weightRow_work _ _ w T A)
    (deltaRow_work x v.1 _ (X.raise (by omega)) (weighted_width t a T A))) 3

def gapBill' (m s : ℕ) := 2*dotCharge m (scalarWidth s m)+qUnit (scalarWidth s m)+3

theorem gapWords_limits (x d v : TapeRow m) (s : ℕ) (xo : x.ok) (do' : d.ok) (vo : v.ok)
    (X : Coeffs x s) (D : Coeffs d s) (V : Coeffs v s) :
    (gapWords x d v).1.width≤3*scalarWidth s m+2 ∧ (gapWords x d v).2≤gapBill' m s := by
  have ⟨AC,AW⟩:=arbitraryDot_work d x s do' xo D X
  have ⟨BC,BW⟩:=arbitraryDot_work d v s do' vo D V
  have F:=addQ_work (scanDot d x).1 (flipQ (scanDot d v).1) AW BW
  refine ⟨raw_sum_width AW BW,?_⟩
  change _+_+(addQ _ _).2+3≤_; unfold gapBill'; omega

def recipSmall (k : ℕ) :=
  let e:=emitSmall k; let p:=pack ⟨⟨false,[true]⟩,e.1⟩
  (p.1,e.2+p.2+3)

theorem recipSmall_read (j : ℕ) :
    CertifiedTape (recipSmall j).1 ∧ (recipSmall j).1.read=1/(j:ℚ) := by
  refine ⟨certified_pack _,?_⟩
  change (pack _).1.read=_
  rw [pack_read]
  simp [Fraction.read,Signed.read,emitSmall_number,Rat.mkRat_eq_div,value]

def recipBill (j : ℕ) := 32*(j+2)^2+invBill (j+1)+3
theorem recipSmall_work (j : ℕ) : (recipSmall j).1.width≤j+2 ∧ (recipSmall j).2≤recipBill j := by
  let e:=emitSmall j; let z : Fraction:=⟨⟨false,[true]⟩,e.1⟩
  have E:=emitSmall_work j; have W : z.width≤j+1 := max_le (by change 1≤_; omega) E.1
  have Q : (pack z).2≤ invBill (j+1) := (pack_work _).trans (Nat.add_le_add_right
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) 3)
  exact ⟨(pack_window z).trans (Nat.add_le_add_right W 1),Nat.add_le_add_right (Nat.add_le_add E.2 Q) 3⟩

theorem reciprocals (m A : ℕ) :
    (recipSmall (8*A^2)).1.read=shift A ∧ (recipSmall (256*A^2)).1.read=tolerance A ∧
    (recipSmall (4096*m*A^2)).1.read=Adaptive.step m A := by
  simp only [(recipSmall_read _).2,shift,tolerance,Adaptive.step,Nat.cast_mul,Nat.cast_pow,Nat.cast_ofNat]
  refine ⟨trivial,trivial,?_⟩
  rw [div_div]; apply congrArg (fun z : ℚ=>1/z); ring

#print axioms moveWords_work
#print axioms gapWords_limits
#print axioms reciprocals
end KiwiLean.R412.BitWork
