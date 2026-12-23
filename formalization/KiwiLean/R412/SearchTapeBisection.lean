import KiwiLean.R412.SearchTapeHomogeneous
import KiwiLean.R412.LPBisection

/-! Exact bisection of the LP's scalar coordinates. The exponentially large
dyadic numerator stays a bit string: moving to the next half interval
uses one zero prepend and, if necessary, binary addition of four. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
def dyadWord (a : Word) (j : ℕ) :=
  let v:=pack ⟨⟨false,a⟩,highBit j⟩
  (v.1,v.2+2*j+4)

theorem dyadWord_spec (a : Word) (j : ℕ) :
    CertifiedTape (dyadWord a j).1 ∧ (dyadWord a j).1.read=ExactLP.dyad (value a) j := by
  refine ⟨certified_pack _,?_⟩
  change (pack _).1.read=_
  rw [pack_read]
  simp [Fraction.read,Signed.read,highBit_num,Rat.mkRat_eq_div,ExactLP.dyad]

def word2 : Word := [false,true]
def word4 : Word := [false,false,true]

def bisectWord (test : Fraction→Bool×ℕ) : ℕ→Word×ℕ
  | 0 => ([true],2)
  | j+1 => let o:=bisectWord test j
           let t:=plus o.1 word2; let c:=dyadWord t.1 j; let v:=test c.1
           let d:=false::o.1
           if v.1 then (d,o.2+t.2+c.2+v.2+4)
           else let p:=plus d word4; (p.1,o.2+t.2+c.2+v.2+p.2+5)

theorem bisectWord_read (dec : ℚ→Bool) (test : Fraction→Bool×ℕ)
    (ht : ∀u,CertifiedTape u → (test u).1=dec u.read) (j : ℕ) :
    value (bisectWord test j).1=ExactLP.left dec j := by
  induction j with
  | zero=>rfl
  | succ j ih =>
    let o:=bisectWord test j
    let a:=(plus o.1 word2).1
    have V : value a=ExactLP.left dec j+2 := by change value (plus _ _).1=_; rw [plus_value,ih]; rfl
    have H:=ht _ (dyadWord_spec a j).1
    rw [(dyadWord_spec a j).2,V] at H
    let d:=false::o.1;let p:=plus d word4
    have D:value d=2*(ExactLP.left dec j) := by
      change 0+2*value (bisectWord test j).1=_;rw [ih,zero_add]
    have F:value p.1=2*(ExactLP.left dec j)+4 := by
      change value (plus d word4).1=_;rw [plus_value,D];rfl
    let c:=dyadWord a j;let z:=test c.1;let t:=plus o.1 word2
    change value ((if z.1 then (d,o.2+t.2+c.2+z.2+4)
      else (p.1,o.2+t.2+c.2+z.2+p.2+5)):Word×ℕ).1=
      (if dec (ExactLP.dyad (ExactLP.left dec j+2) j) then _ else _)
    change z.1=dec (ExactLP.dyad (ExactLP.left dec j+2) j) at H
    rw [H];split
    · exact D
    exact F

theorem bisectWord_len (test : Fraction→Bool×ℕ) (j : ℕ) : (bisectWord test j).1.length≤2*j+3 := by
  induction j with
  | zero => change 1≤3;decide
  | succ j ih =>
    let o:=bisectWord test j
    have H:=(plus_size (false::o.1) word4).1
    change (plus (false::o.1) word4).1.length=max (o.1.length+1) 3+1 at H
    change o.1.length≤2*j+3 at ih
    rw [bisectWord]; dsimp only; split
    · change o.1.length+1≤_; omega
    change (plus (false::o.1) word4).1.length≤_; omega

def cutBill (J K : ℕ) :=
  25*(2*J+6)+(500*(2*J+7)^3+3+2*J+4)+K+25*(2*J+8)+5

theorem bisectWord_cost (test : Fraction→Bool×ℕ) (dec : ℚ→Bool)
    (ht : ∀u,CertifiedTape u → (test u).1=dec u.read) (J K : ℕ)
    (hk : ∀u,CertifiedTape u → Short (J+3) u.read → (test u).2≤K)
    (j : ℕ) (hj : j≤J) : (bisectWord test j).2≤2+j*cutBill J K := by
  induction j with
  | zero => simp [bisectWord]
  | succ j ih =>
    let o:=bisectWord test j; let t:=plus o.1 word2; let c:=dyadWord t.1 j
    have hw : o.1.length≤2*j+3 := bisectWord_len test j
    have T:=plus_size o.1 word2
    change t.1.length=max o.1.length 2+1 ∧ t.2≤25*(o.1.length+2+1) at T
    let r : Fraction:=⟨⟨false,t.1⟩,highBit j⟩
    have rr : r.width≤2*J+5 := by change max t.1.length (highBit j).length≤_; rw [highBit_width]; omega
    have pc := (pack_work r).trans (Nat.add_le_add_right
      (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (show r.width+2≤2*J+7 by omega) _)) _)
    have C : c.2≤500*(2*J+7)^3+3+2*J+4 := by change (pack r).2+2*j+4≤_; omega
    have spec:=dyadWord_spec t.1 j
    have value' : value t.1=ExactLP.left dec j+2 := by
      change value (plus _ _).1=_; rw [plus_value,bisectWord_read dec test ht]; rfl
    have V := hk c.1 spec.1 (by rw [spec.2,value']; exact (ExactLP.left_short dec j).mono (by omega))
    have Z := (plus_size (false::o.1) word4).2
    change (plus (false::o.1) word4).2≤25*(o.1.length+1+3+1) at Z
    have old : o.2≤2+j*cutBill J K := ih (by omega)
    rw [bisectWord,Nat.succ_mul]; dsimp only; split
    · change o.2+t.2+c.2+(test c.1).2+4≤_; unfold cutBill at *; omega
    change o.2+t.2+c.2+(test c.1).2+(plus (false::o.1) word4).2+5≤_
    unfold cutBill at *; omega

#print axioms bisectWord_read
#print axioms bisectWord_cost
end KiwiLean.R412.BitWork
