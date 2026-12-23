import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.SearchLPTapeDot

/-! The rank-one contraction used both for rescaling the full matrix
and on return of a positive LP certificate. A single computed dot
product and one scalar are shared across the entire vector. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Finset Adaptive Adaptive.Rescale
variable {m : ℕ}

def sixteenth : Fraction := ⟨⟨false,[true]⟩,[false,false,false,false,true]⟩
theorem sixteenth_read : sixteenth.read=1/16 := by norm_num [sixteenth,Fraction.read,Signed.read,value,Rat.mkRat_eq_div]
theorem sixteenth_width : sixteenth.width=5 := rfl

def minusTerm (p a b : Fraction) :=
  let v := mulQ p b
  let z := addQ a (flipQ v.1)
  (z.1,v.2+z.2+3)

theorem minusTerm_read (p a b : Fraction) (ok : a.valid) :
    (minusTerm p a b).1.read=a.read-p.read*b.read := by
  change (addQ _ _).1.read=_
  rw [addQ_read ok (show (flipQ (mulQ p b).1).valid from mulQ_valid p b),flipQ_read,mulQ_read]
  ring

def contract (w x : TapeRow m) :=
  let d := scanDot x w; let p := mulQ d.1 sixteenth
  let t := tabulate fun j =>
    let a := x.fetch j; let b := w.fetch j; let c := minusTerm p.1 a.1 b.1
    (c.1,a.2+b.2+c.2+3)
  (t.1,d.2+p.2+t.2+4)

theorem contract_read (w x : TapeRow m) (ok : x.ok) :
    (contract w x).1.point=shrink w.point x.point := by
  funext j
  unfold TapeRow.point contract
  rw [fetch_tabulate,minusTerm_read _ _ _ (ok j).1,mulQ_read,sixteenth_read,scanDot_reads]
  change x.point j-(∑i,x.point i*w.point i)*(1/16)*w.point j=x.point j-(dot x.point w.point/16)*w.point j
  unfold dot; ring

theorem contract_ok (w x : TapeRow m) : (contract w x).1.ok := by
  intro i; unfold contract; rw [fetch_tabulate]; exact certified_plus .. 

def termBill (w : ℕ) := 2*qUnit (3*w+1)+3

theorem minusTerm_work {w : ℕ} (p a b : Fraction) (hp : p.width≤w)
    (ha : a.width≤w) (hb : b.width≤w) : (minusTerm p a b).2≤termBill w := by
  let v := mulQ p b; let k := 3*w+1
  have wk : w≤k := by dsimp [k]; omega
  have V : v.1.width≤k := raw_prod_width hp hb
  have C : v.2≤qUnit k := mulQ_work _ _ (hp.trans wk) (hb.trans wk)
  have Z := addQ_work a (flipQ v.1) (ha.trans wk) (show (flipQ v.1).width≤k from V)
  change v.2+(addQ a (flipQ v.1)).2+3≤2*qUnit k+3
  omega

def contractBill (m b : ℕ) := dotCharge m b+qUnit b+
    (1+m*(4*m+termBill (3*b+1)+10)+(m+1)*(m+2)+3)+4

theorem contract_work (w x : TapeRow m) (b : ℕ) (bw : 5≤b)
    (dims : ∀j,(x.fetch j).1.width≤b ∧ (w.fetch j).1.width≤b)
    (ps : ∀S : Finset (Fin m),Within b (∑j∈S,x.point j*w.point j)) :
    (contract w x).2≤contractBill m b := by
  let d := scanDot x w; let p := mulQ d.1 sixteenth
  have D : d.2≤dotCharge m b := scanDot_cost x w (by omega) dims ps
  have dl : d.1.width≤b := (dot_certified x w).2 b (by
    rw [scanDot_reads]; exact ps univ)
  have S : sixteenth.width≤b := sixteenth_width ▸ bw
  have P : p.2≤qUnit b := mulQ_work _ _ dl S
  have PL : p.1.width≤3*b+1 := raw_prod_width dl S
  let f (j : Fin m) :=
    let a := x.fetch j; let v := w.fetch j; let c := minusTerm p.1 a.1 v.1
    (c.1,a.2+v.2+c.2+3)
  have byCoord (j) : (f j).2≤4*m+termBill (3*b+1)+7 := by
    have X := fetch_work x j; have Y := fetch_work w j
    have Z := minusTerm_work p.1 (x.fetch j).1 (w.fetch j).1 PL
      ((dims j).1.trans (by omega)) ((dims j).2.trans (by omega))
    change (x.fetch j).2+(w.fetch j).2+(minusTerm _ _ _).2+3≤_; omega
  have T := tabulate_work f _ byCoord
  change d.2+p.2+(tabulate f).2+4≤_
  unfold contractBill
  rw [show 4*m+termBill (3*b+1)+7+3=4*m+termBill (3*b+1)+10 by omega] at T
  omega

def mixedWidth (m B C s t : ℕ) := (B+C)+(B+C)+(m+(s+t))+5

theorem arrays_contract {dx dw B C s t : ℕ} (w x : TapeRow m) (wx : x.ok) (ww : w.ok)
    (hδ : 0<dx) (hε : 0<dw) (bx : dx≤2^B) (by' : dw≤2^C)
    (gx : Fixed dx x.point) (gw : Fixed dw w.point)
    (sx : size x.point≤((2:ℚ)^s)^2) (sw : size w.point≤((2:ℚ)^t)^2) :
    (contract w x).2≤contractBill m (mixedWidth m B C s t) := by
  let b := mixedWidth m B C s t
  let k := (B+C)+(B+C)+(m+(s+t))+4
  apply contract_work w x b (by dsimp [b,mixedWidth]; omega)
  · intro j
    exact ⟨(wx j).2 _ (((gx.short hδ bx sx j).mono (c:=k) (by dsimp only [k]; omega)).within),
      (ww j).2 _ (((gw.short hε by' sw j).mono (c:=k) (by dsimp only [k]; omega)).within)⟩
  intro S
  have comb : dx*dw≤2^(B+C) := by rw [pow_add]; exact Nat.mul_le_mul bx by'
  have X : Fixed (dx*dw) x.point := fun j => (gx j).bump (dvd_mul_right ..)
  have W : Fixed (dx*dw) w.point := fun j => (gw j).bump (dvd_mul_left ..)
  exact ((partial_dot_bits (Nat.mul_pos hδ hε) comb X W sx sw S).mono (c:=k)
    (by dsimp only [k]; omega)).within

#print axioms contract_read
#print axioms arrays_contract
end KiwiLean.R412.BitWork
