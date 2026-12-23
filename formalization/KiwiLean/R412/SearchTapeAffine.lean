import KiwiLean.R412.SearchTapeRoundDirection
import KiwiLean.R412.SearchLPTapeDot
import KiwiLean.R412.QuadraticStep
import KiwiLean.R412.ShortNet

/-! Stored affine corrections: general signed subtraction, rational scalar
multiplication, atomwise update and arbitrary signed dot products. The
intermediate denominator allowance of a sum is linear in its length,
not exponential along the sequence of partial sums. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

def minusQ (a b : Fraction) := addQ a (flipQ b)
theorem minusQ_read {a b : Fraction} (ha : a.valid) (hb : b.valid) :
    (minusQ a b).1.read=a.read-b.read := by
  rw [minusQ,addQ_read ha (show (flipQ b).valid from hb),flipQ_read,sub_eq_add_neg]

def deltaRow (a b : TapeRow m) := tabulate fun i=>
  let x:=a.fetch i; let y:=b.fetch i; let d:=minusQ x.1 y.1
  (d.1,x.2+y.2+d.2+4)
def weightRow (s : Fraction) (a : TapeRow m) := tabulate fun i=>
  let x:=a.fetch i; let v:=mulQ s x.1; (v.1,x.2+v.2+3)

theorem deltaRow_spec (a b : TapeRow m) (ao : a.ok) (bo : b.ok) :
    (deltaRow a b).1.ok ∧ (deltaRow a b).1.point=direction a.point b.point := by
  constructor
  · intro j; unfold deltaRow; rw [fetch_tabulate]; exact certified_plus .. 
  funext j; unfold deltaRow TapeRow.point; rw [fetch_tabulate]; exact minusQ_read (ao j).1 (bo j).1

theorem weightRow_spec (s : Fraction) (a : TapeRow m) :
    (weightRow s a).1.ok ∧ (weightRow s a).1.point=fun j=>s.read*a.point j := by
  constructor
  · intro j; unfold weightRow; rw [fetch_tabulate]; exact certified_product .. 
  funext j; unfold weightRow TapeRow.point; rw [fetch_tabulate]; exact mulQ_read ..

def RowsFit (a : TapeRow m) (w : ℕ) := ∀j,(a.fetch j).1.width≤w
def Coeffs (a : TapeRow m) (s : ℕ) := ∀j,Short s (a.point j)
theorem Coeffs.windows {a : TapeRow m} {s : ℕ} (co : a.ok) (c : Coeffs a s) : RowsFit a (s+1) :=
  fun i=>(co i).2 _ (c i).within

def crossBill (m w : ℕ) := 1+m*(4*m+qUnit w+11)+(m+1)*(m+2)+3

theorem deltaRow_work (a b : TapeRow m) (w : ℕ) (A : RowsFit a w) (B : RowsFit b w) :
    (deltaRow a b).2≤crossBill m w := by
  apply tabulate_work _ (4*m+qUnit w+8)
  intro j; have ac:=fetch_work a j; have bc:=fetch_work b j
  have H:=addQ_work (a.fetch j).1 (flipQ (b.fetch j).1) (A j) (B j)
  change _+_+(addQ _ _).2+4≤_; omega

theorem weightRow_work (s : Fraction) (a : TapeRow m) (w : ℕ) (sw : s.width≤w) (A : RowsFit a w) :
    (weightRow s a).2≤crossBill m w := by
  apply tabulate_work _ (4*m+qUnit w+8)
  intro j; have ac:=fetch_work a j; have H:=mulQ_work s (a.fetch j).1 sw (A j)
  change _+(mulQ _ _).2+3≤_; omega

def scalarWidth (s m : ℕ):=Short.totalBits (s+s+(s+s)) m+s+1

theorem arbitraryDot_work (a b : TapeRow m) (s : ℕ) (ao : a.ok) (bo : b.ok)
    (A : Coeffs a s) (B : Coeffs b s) :
    (scanDot a b).2≤dotCharge m (scalarWidth s m) ∧ (scanDot a b).1.width≤scalarWidth s m := by
  let w:=scalarWidth s m
  have part (S : Finset (Fin m)) : Short (Short.totalBits (s+s+(s+s)) m) (∑j∈S,a.point j*b.point j) :=
    Short.total ((Finset.card_le_univ _).trans_eq (Fintype.card_fin m)) (fun j _=>(A j).times (B j))
  have p' (S : Finset (Fin m)) : Within w (∑j∈S,a.point j*b.point j) := by
    exact ((part S).mono (Nat.le_add_right _ s)).within
  constructor
  · apply scanDot_cost a b (by dsimp only [w,scalarWidth]; omega) _ p'
    intro j
    have H := Coeffs.windows ao A j; have K:=Coeffs.windows bo B j
    dsimp only [w,scalarWidth]; constructor <;> omega
  apply (dot_certified a b).2
  rw [scanDot_reads]; simpa using p' Finset.univ

def shiftWords (x a : TapeRow m) (s : Fraction) :=
  let v:=weightRow s a; let d:=deltaRow x v.1
  (d.1,v.2+d.2+3)
def moveWords (x v : TapeRow m) (s : Fraction) :=
  let a:=deltaRow v x; let b:=weightRow s a.1; let y:=addRow x b.1
  (y.1,a.2+b.2+y.2+4)
def gapWords (x d v : TapeRow m) :=
  let a:=scanDot d x; let b:=scanDot d v; let g:=minusQ a.1 b.1
  (g.1,a.2+b.2+g.2+3)

theorem moveWords_spec (x v : TapeRow m) (s : Fraction) (xo : x.ok) (vo : v.ok) :
    (moveWords x v s).1.ok ∧ (moveWords x v s).1.point=move x.point v.point s.read := by
  let a:=deltaRow v x; let b:=weightRow s a.1
  have A:=deltaRow_spec v x vo xo; have B:=weightRow_spec s a.1
  refine ⟨addRow_ok x b.1,?_⟩
  change (addRow x b.1).1.point=_
  rw [addRow_read _ _ xo B.1,B.2,A.2]; rfl

theorem shiftWords_spec (x a : TapeRow m) (s : Fraction) (xo : x.ok) :
    (shiftWords x a s).1.ok ∧ (shiftWords x a s).1.point=fun i=>x.point i-s.read*a.point i := by
  let v:=weightRow s a
  have V:=weightRow_spec s a; have D:=deltaRow_spec x v.1 xo V.1
  refine ⟨D.1,?_⟩; rw [show (shiftWords x a s).1=(deltaRow x v.1).1 by rfl,D.2,V.2]; rfl

theorem gapWords_spec (x d v : TapeRow m) :
    CertifiedTape (gapWords x d v).1 ∧ (gapWords x d v).1.read=dot d.point x.point-dot d.point v.point := by
  refine ⟨certified_plus ..,?_⟩
  change (minusQ _ _).1.read=_
  rw [minusQ_read (scanDot_valid ..) (scanDot_valid ..),scanDot_reads,scanDot_reads]; rfl

#print axioms arbitraryDot_work
#print axioms moveWords_spec
#print axioms gapWords_spec
end KiwiLean.R412.BitWork
