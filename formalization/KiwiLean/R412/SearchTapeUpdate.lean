import KiwiLean.R412.SearchTapeArray
import KiwiLean.R412.SearchLPFactorTape

/-! Stored coordinate arithmetic and the feasibility predicate. Every
coordinate fetch, rational operation, generation pass, and comparison is
charged. These operators are shared by normalization and the perceptron. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

open Adaptive Adaptive.Rescale
variable {m : ℕ}

def TapeRow.ok (x : TapeRow m) := ∀ j,CertifiedTape (x.fetch j).1

private theorem zero_certified : CertifiedTape zeroTape := by
  refine ⟨zeroTape_ok.2.1,?_⟩
  intro w h
  have H := h.2
  rw [zeroTape_ok.1] at H
  change 1<2^w at H
  rw [zeroTape_ok.2.2]
  cases w <;> simp_all

theorem dot_certified (x y : TapeRow m) : CertifiedTape (scanDot x y).1 := by
  change CertifiedTape (evalPairs _).1
  generalize (gather (paired x y) (List.finRange m)).1=l
  cases l with
  | nil => exact zero_certified
  | cons p l => rcases p with ⟨u,v⟩; exact certified_plus .. 

def zrow (m : ℕ) := tabulate (m:=m) (fun _ => (zeroTape,1))

theorem zrow_read : (zrow m).1.point=0 := by
  funext i; change ((tabulate _).1.fetch i).1.read=0
  rw [fetch_tabulate]; exact zeroTape_ok.1

theorem zrow_ok : (zrow m).1.ok := by
  intro i; unfold zrow; rw [fetch_tabulate]; exact zero_certified

def addRow (x y : TapeRow m) :=
  tabulate fun i =>
    let a := x.fetch i; let b := y.fetch i; let z := addQ a.1 b.1
    (z.1,a.2+b.2+z.2+3)

theorem addRow_read (x y : TapeRow m) (hx : x.ok) (hy : y.ok) :
    (addRow x y).1.point=x.point+y.point := by
  funext i; unfold TapeRow.point addRow; rw [fetch_tabulate]
  exact addQ_read (hx i).1 (hy i).1

theorem addRow_ok (x y : TapeRow m) : (addRow x y).1.ok := by
  intro i; unfold addRow; rw [fetch_tabulate]; exact certified_plus ..

theorem addRow_work (x y : TapeRow m) (w : ℕ) (H : ∀j,(x.fetch j).1.width≤w ∧ (y.fetch j).1.width≤w) :
    (addRow x y).2≤1+m*(4*m+qUnit w+10)+(m+1)*(m+2)+3 := by
  let B := 4*m+qUnit w+7
  apply (tabulate_work _ B ?_).trans (by dsimp only [B]; rw [show 4*m+qUnit w+7+3=4*m+qUnit w+10 by omega])
  intro j
  change (x.fetch j).2+(y.fetch j).2+(addQ _ _).2+3≤B
  have A := addQ_work _ _ (H j).1 (H j).2
  have X := fetch_work x j; have Y := fetch_work y j
  dsimp only [B]; omega

def scalarRow (r : Word) (x : TapeRow m) :=
  tabulate fun j =>
    let a := x.fetch j; let p := mulQ (integral r) a.1
    (p.1,a.2+p.2+2)

theorem scalarRow_read (r : Word) (x : TapeRow m) :
    (scalarRow r x).1.point=mult (value r) x.point := by
  funext i; unfold TapeRow.point scalarRow; rw [fetch_tabulate]
  exact (mulQ_read _ _).trans (by rw [integral_read]; rfl)

theorem scalarRow_ok (r : Word) (x : TapeRow m) : (scalarRow r x).1.ok := by
  intro i; unfold scalarRow; rw [fetch_tabulate]; exact certified_product ..

def normRow (L : ℕ) (x : TapeRow m) :=
  let z := scanDot x x; let r := factorTape z.1 (L+1); let t := scalarRow r.1 x
  (t.1,z.2+r.2+t.2+3)

theorem normRow_read (L : ℕ) (x : TapeRow m) :
    (normRow L x).1.point=normalized L x.point := by
  change (scalarRow _ x).1.point=_
  rw [scalarRow_read,factorTape_reads x.point (scanDot x x).1 (scanDot_reads ..)]
  rfl

theorem normRow_ok (L : ℕ) (x : TapeRow m) : (normRow L x).1.ok := scalarRow_ok _ x

def badTest (a x : TapeRow m) :=
  let v := scanDot a x; let p := nonposQ v.1
  (p.1,v.2+p.2+3)

theorem badTest_read (a x : TapeRow m) : (badTest a x).1=true ↔ dot a.point x.point≤0 := by
  change (nonposQ _).1=true ↔ _
  rw [nonposQ_read (scanDot_valid ..),scanDot_reads]; rfl

open Finset
def probeCost (m w : ℕ) := dotCharge m w+4+5*w+3

theorem badTest_work (a x : TapeRow m) (w : ℕ) (hw : 1≤w)
    (dims : ∀i,(a.fetch i).1.width≤w ∧ (x.fetch i).1.width≤w)
    (ps : ∀S : Finset (Fin m),Within w (∑j∈S,a.point j*x.point j)) :
    (badTest a x).2≤probeCost m w := by
  let v := scanDot a x; let p := nonposQ v.1
  have V : v.2≤dotCharge m w := scanDot_cost a x hw dims ps
  have H : Within w v.1.read := by change Within w (scanDot _ _).1.read; rw [scanDot_reads]; exact ps univ
  have len : v.1.width≤w := (dot_certified a x).2 w H
  have P : p.2≤4+5*w := (nonposQ_work _).trans (by omega)
  change v.2+p.2+3≤dotCharge m w+4+5*w+3
  omega

#print axioms addRow_read
#print axioms normRow_read
#print axioms badTest_work
end KiwiLean.R412.BitWork
