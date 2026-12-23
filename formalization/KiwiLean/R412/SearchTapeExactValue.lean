import KiwiLean.R412.SearchTapeBisection
import KiwiLean.R412.SearchTapeRecoveryBudget

/-! A coordinate minimum is reconstructed by the actual finite bitwise
dyadic decisions and the stored continued fraction. The complexity
bound applies to every Boolean test, even when it is not monotone. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
def exactWord (test : Fraction→Bool×ℕ) (B : ℕ) :=
  let j:=ExactLP.depth B; let a:=bisectWord test j; let b:=plus a.1 word4
  let l:=dyadWord a.1 j; let u:=dyadWord b.1 j
  let x:=recoverWord (2*(B+4)) l.1 u.1
  (x.1,a.2+b.2+l.2+u.2+x.2+6)

theorem exactWord_read (dec : ℚ→Bool) (test : Fraction→Bool×ℕ)
    (ht : ∀u,CertifiedTape u → (test u).1=dec u.read) (B : ℕ) :
    CertifiedTape (exactWord test B).1 ∧ (exactWord test B).1.read=ExactLP.exactValue dec B := by
  let j:=ExactLP.depth B; let a:=bisectWord test j; let b:=plus a.1 word4
  have K : value a.1=ExactLP.left dec j := bisectWord_read dec test ht j
  have E : value b.1=ExactLP.left dec j+4 := by change value (plus _ _).1=_; rw [plus_value,K]; rfl
  have L:=dyadWord_spec a.1 j; have U:=dyadWord_spec b.1 j
  refine ⟨recoverWord_ok _ L.1,?_⟩
  change (recoverWord _ _ _).1.read=_
  rw [recoverWord_read _ L.1 U.1,L.2,U.2,K,E]; rfl

theorem dyad_work (a : Word) (j w : ℕ) (A : a.length≤w) (J : j+1≤w) :
    (dyadWord a j).2≤ invBill w+2*j+4 := by
  let x : Fraction:=⟨⟨false,a⟩,highBit j⟩
  have W : x.width≤w := max_le A ((highBit_width _).le.trans J)
  have C := (pack_work x).trans (Nat.add_le_add_right (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left (show x.width+2≤w+2 by omega) _)) 3)
  exact Nat.add_le_add_right (Nat.add_le_add_right C _) _

def exactWordBill (B K : ℕ) :=
  let j:=ExactLP.depth B; let f:=2*(B+4)
  2+j*cutBill j K+25*(2*j+7)+2*(invBill (2*j+6)+2*j+4)+(1+f*recoveryBill (2*(j+3)+1) f)+6

def exactWordWidth (B : ℕ) := backWidth (2*(ExactLP.depth B+3)+1) (2*(B+4))

theorem exactWord_limits (dec : ℚ→Bool) (test : Fraction→Bool×ℕ)
    (ht : ∀u,CertifiedTape u → (test u).1=dec u.read) (B K : ℕ)
    (hk : ∀u,CertifiedTape u → Short (ExactLP.depth B+3) u.read → (test u).2≤K) :
    (exactWord test B).1.width≤exactWordWidth B ∧ (exactWord test B).2≤exactWordBill B K := by
  let j:=ExactLP.depth B; let f:=2*(B+4); let a:=bisectWord test j; let b:=plus a.1 word4
  let l:=dyadWord a.1 j; let u:=dyadWord b.1 j; let v:=recoverWord f l.1 u.1
  let N:=ExactLP.left dec j
  have K' : value a.1=N := bisectWord_read dec test ht j
  have E : value b.1=N+4 := by change value (plus _ _).1=_; rw [plus_value,K']; rfl
  have AC : a.2≤2+j*cutBill j K := bisectWord_cost test dec ht j K hk j le_rfl
  have A : a.1.length≤2*j+3 := bisectWord_len test j
  have Y:=plus_size a.1 word4
  change b.1.length=max a.1.length 3+1 ∧ b.2≤25*(a.1.length+3+1) at Y
  have lc:=dyad_work a.1 j (2*j+6) (by omega) (by omega)
  have uc:=dyad_work b.1 j (2*j+6) (by omega) (by omega)
  have ⟨L,lr⟩:=dyadWord_spec a.1 j; have ⟨U,ur⟩:=dyadWord_spec b.1 j
  rw [K'] at lr; rw [E] at ur
  have nr : 2^j≤N ∧ N+4≤5*2^j := ExactLP.left_bounds dec j
  have pr : (0:ℚ)<2^j := by positivity
  have dy (t : ℕ) (h : t≤5*2^j) : RecoveryHeight (2^(j+3)) (ExactLP.dyad t j) := by
    refine ⟨t,2^j,by positivity,?_,?_,?_⟩
    · rw [pow_add]; norm_num; omega
    · exact Nat.pow_le_pow_right (by decide) (by omega)
    simp [ExactLP.dyad]
  have lr1 : 1≤l.1.read := by rw [lr,ExactLP.dyad,le_div_iff₀ pr,one_mul]; exact_mod_cast nr.1
  have ord : l.1.read≤u.1.read := by rw [lr,ur,ExactLP.dyad,ExactLP.dyad]; gcongr; exact Nat.le_add_right ..
  obtain ⟨width,vw⟩ := recoverWord_limits (A:=j+3) (J:=f) le_rfl L U lr1 ord
    (lr ▸ dy N (by omega)) (ur ▸ dy (N+4) nr.2)
  refine ⟨width,?_⟩
  change v.2≤1+f*recoveryBill (2*(j+3)+1) f at vw
  change l.2≤_ at lc; change u.2≤_ at uc
  change a.2+b.2+l.2+u.2+v.2+6≤exactWordBill B K
  unfold exactWordBill; change _≤2+j*cutBill j K+25*(2*j+7)+2*(invBill (2*j+6)+2*j+4)+(1+f*recoveryBill (2*(j+3)+1) f)+6
  omega

#print axioms exactWord_read
#print axioms exactWord_limits
end KiwiLean.R412.BitWork
