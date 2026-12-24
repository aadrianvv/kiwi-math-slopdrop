import KiwiLean.R412.SearchTapeStateMap
import KiwiLean.R412.LPDecisionBudget

/-! Form the affine homogeneous matrix from an actual table of input
inequalities. A dyadic denominator of size 2^b is written in b+1
bits; neither the feasibility routine nor the materializer enumerates
its possible numerical values. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.Rescale
open Adaptive.ExactLP (Row)

def highBit : ℕ→Word
  | 0 => [true]
  | j+1 => false::highBit j

theorem highBit_num (j) : value (highBit j)=2^j := by
  induction j with | zero => rfl | succ j ih => simp [highBit,value,ih,pow_succ]; omega
theorem highBit_width (j) : (highBit j).length=j+1 := by induction j with | zero=>rfl | succ j ih=>simp [highBit,ih]

def marginWord (j : ℕ) : Fraction:=⟨⟨false,[true]⟩,highBit j⟩
theorem marginWord_value (j) : (marginWord j).read=margin j := by
  simp [marginWord,Fraction.read,Signed.read,value,highBit_num,Rat.mkRat_eq_div,margin]
theorem marginWord_valid (j) : (marginWord j).valid := by
  change 0<value (highBit j); rw [highBit_num]; positivity
theorem marginWord_width (j) : (marginWord j).width=j+1 := by
  change max 1 (highBit j).length=_; rw [highBit_width]; omega

structure Inequality (m : ℕ) where
  rhs : Fraction
  row : TapeRow m

def origCell {m} (t : Inequality m) (d : Fraction) (j : Fin (m+1)) : Fraction×ℕ :=
  Fin.cases (addQ t.rhs d) (fun k=>
    let a:=t.row.fetch k; let z:=mulQ (bitsOf (-2)) a.1
    (z.1,a.2+z.2+3)) j

def boxVal {m} (neg : Bool) (k j : Fin (m+1)) : Fraction :=
  if k=0 then (if j=0 then bitsOf 1 else zeroTape)
  else if j=0 then bitsOf 2 else if k=j then (if neg then bitsOf (-1) else bitsOf 1) else zeroTape

theorem boxVal_num {m} (neg : Bool) (k j : Fin (m+1)) :
    (boxVal neg k j).read=(if k=0 then ExactLP.unit 0 else
      if neg then mult 2 (ExactLP.unit 0)-ExactLP.unit k else mult 2 (ExactLP.unit 0)+ExactLP.unit k) j := by
  cases neg <;> by_cases he:k=0 <;> by_cases hh:j=0 <;> by_cases h:k=j <;>
    simp_all [boxVal,ExactLP.unit,mult,zeroTape_ok.1,bitsOf_read] <;> grind

def emitScaled {m} (scale : Fraction) (f : Fin m→Fraction×ℕ) := tabulate fun j=>
  let t:=f j; let z:=mulQ scale t.1; (z.1,t.2+z.2+2)

theorem emitScaled_value {m} (scale : Fraction) (f : Fin m→Fraction×ℕ) :
    (emitScaled scale f).1.point=mult scale.read (fun j=>(f j).1.read) := by
  funext j; unfold emitScaled TapeRow.point; rw [fetch_tabulate,mulQ_read]; rfl

theorem emitScaled_ok {m} (scale : Fraction) (f : Fin m→Fraction×ℕ) : (emitScaled scale f).1.ok := by
  intro j; unfold emitScaled; rw [fetch_tabulate]; exact certified_product .. 

def mainMatrixRow {m : ℕ} (u v : Fraction) (t : Inequality m) := emitScaled u (origCell t v)
def auxMatrixRow {m} (u : Fraction) (neg : Bool) (i : Fin (m+1)) :=
  emitScaled u (fun j=>(boxVal neg i j,4*(m+1)+7))

theorem mainMatrixRow_value {ι : Type} [Fintype ι] {m : ℕ} (P : System ι m) (i : ι) (s : ℕ)
    (t : Inequality m) (h : t.rhs.read=P.rhs i) (hr : t.row.point=P.row i) (hv : t.rhs.valid) :
    (mainMatrixRow (marginWord (s+2+(m+1))) (marginWord (ExactLP.slackBits m (Fintype.card ι) s+1)) t).1.point=
      ExactLP.matrix P s (.inl i) := by
  rw [mainMatrixRow,emitScaled_value,marginWord_value]
  apply congrArg (mult _)
  funext j; cases j using Fin.cases with
  | zero =>
    simp [origCell,ExactLP.affine,ExactLP.pack,addQ_read hv (marginWord_valid _),h,marginWord_value]
  | succ k =>
    change (mulQ _ _).1.read=_
    rw [mulQ_read,bitsOf_read]
    change (-2)*t.row.point k=(-2)*P.row i k
    rw [hr]

theorem auxMatrixRow_value {ι : Type} [Fintype ι] {m : ℕ} (P : System ι m) (s : ℕ)
    (i : Fin (m+1)) (neg : Bool) :
    (auxMatrixRow (marginWord (s+2+(m+1))) neg i).1.point =
      ExactLP.matrix P s (if neg then .inr (.inr i) else .inr (.inl i)) := by
  rw [auxMatrixRow,emitScaled_value,marginWord_value]
  cases neg with
  | false=>
    apply congrArg (mult _); funext j
    simpa [ExactLP.affine] using boxVal_num false i j
  | true=>
    apply congrArg (mult _); funext j
    simpa [ExactLP.affine] using boxVal_num true i j

#print axioms mainMatrixRow_value
#print axioms auxMatrixRow_value
end KiwiLean.R412.BitWork
