import KiwiLean.R412.SearchTapePackBound
import KiwiLean.R412.SearchTapeRecovery
import KiwiLean.R412.SearchLPTapeDot
import KiwiLean.R412.LPObjective

/-! Polynomial cost of the forward and backward continued-fraction pass.
Forward operands use the proved shrinking interval-height bound. On
unwinding, the return value need not itself have that height: each
inverse/affine return adds only twice the current quotient word length. -/
set_option autoImplicit false
set_option maxHeartbeats 450000
namespace KiwiLean.R412.BitWork
open Adaptive
theorem natFrac_limits (k : Word) {w : ℕ} (H : k.length≤w) (h : 1≤w) :
    (natFrac k).1.width≤w+1 ∧ (natFrac k).2≤ invBill w := by
  have I : (integral k).width≤w := max_le H h
  exact ⟨(pack_window _).trans (Nat.add_le_add_right I 1),(pack_work _).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left (by omega) _)) 3)⟩

def gapBill (w : ℕ) := qUnit w+invBill (3*w+2)+3

theorem gap_work (x : Fraction) (k : Word) {w : ℕ} (h : 1≤w) (X : x.width≤w) (K : k.length≤w) :
    (gapInverse x k).2≤gapBill w := by
  let t:=addQ x (flipQ (integral k))
  have B : (flipQ (integral k)).width≤w := max_le K h
  have A : t.1.width≤3*w+2 := raw_sum_width X B
  exact Nat.add_le_add_right (Nat.add_le_add (addQ_work _ _ X B) (inv_limits _ A).2) 3

def headBill (w : ℕ) :=
  let v:=w+6
  200*(w+2)^2+2+25*(w+4)+2*invBill v+3*(qUnit v+5*(3*v+2)+7)+2*gapBill v+12

private theorem headArith {k z a b s t e g h K Z A C G : ℕ}
    (hk : k≤K) (hz : z≤Z) (ha : a≤A) (hb : b≤A) (hs : s≤C) (ht : t≤C)
    (he : e≤C) (hg : g≤G) (hh : h≤G) :
    k+z+a+b+s+t+e+g+h+12≤K+Z+2*A+3*C+2*G+12 := by omega

theorem recHead_limits (l u : Fraction) {w : ℕ} (L : l.width≤w) (U : u.width≤w) :
    let r:=(recHead l u).1
    r.k.length≤w+2 ∧ r.now.width≤w+6 ∧ r.more.width≤w+6 ∧ (recHead l u).2≤headBill w := by
  intro r
  let k:=floorN l; let z:=plus k.1 [true]; let a:=natFrac k.1; let b:=natFrac z.1
  let v:=w+6
  have K:=floorN_work l L; change k.1.length≤w+2 ∧ k.2≤200*(w+2)^2+2 at K
  have Z:=plus_size k.1 [true]
  change z.1.length=max k.1.length 1+1 ∧ z.2≤25*(k.1.length+1+1) at Z
  have A:=natFrac_limits k.1 (w:=w+5) (by omega) (by omega)
  have B:=natFrac_limits z.1 (w:=w+5) (by omega) (by omega)
  have al : a.1.width≤v := A.1; have bl : b.1.width≤v := B.1
  have ac := (natFrac_limits k.1 (w:=v) (by dsimp only [v]; omega) (by dsimp only [v]; omega)).2
  have bc := (natFrac_limits z.1 (w:=v) (by dsimp only [v]; omega) (by dsimp only [v]; omega)).2
  have lk : l.width≤v := L.trans (Nat.le_add_right ..)
  have uk : u.width≤v := U.trans (Nat.le_add_right ..)
  have kk : k.1.length≤v := by dsimp only [v]; omega
  have S:=leQ_work l a.1 lk al; have T:=leQ_work a.1 l al lk; have E:=leQ_work b.1 u bl uk
  have gapL:=gap_work l k.1 (w:=v) (by dsimp [v]; omega) lk kk
  have gapU:=gap_work u k.1 (w:=v) (by dsimp [v]; omega) uk kk
  have zc : z.2≤25*(w+4) := Z.2.trans (Nat.mul_le_mul_left _ (by have u:=K.1; omega))
  exact ⟨K.1,al,bl,headArith K.2 zc ac bc S T E gapU gapL⟩

theorem recovery_within {q : ℚ} {A : ℕ} (H : RecoveryHeight (2^A) q) : Within (2*A+1) q := by
  obtain ⟨a,d,hd,ha,hD,e⟩:=H
  have dr : (0:ℚ)<d := by exact_mod_cast hd
  have de : q.den≤d := ExactLP.denominator_of_int hd (z:=(a:ℤ)) (by rw [e,div_mul_cancel₀ _ dr.ne']; norm_cast)
  have abs : |q|≤(2:ℚ)^A := by
    rw [e,abs_of_nonneg (by positivity)]
    calc (a:ℚ)/d ≤ a := div_le_self (by positivity) (by exact_mod_cast hd)
         _ ≤ _ := by exact_mod_cast ha
  have S:=Short.combine (de.trans hD) abs
  simpa only [two_mul] using S.within

def backWidth (w j : ℕ) := (j+1)*(4*w+12)
def recoveryBill (w J : ℕ) := headBill w+invBill (backWidth w J)+shiftBudget (backWidth w J+1)+5

theorem recoverWord_limits {A J j : ℕ} (hj : j≤J) {l u : Fraction}
    (lv : CertifiedTape l) (uv : CertifiedTape u) (one : 1≤l.read) (rank : l.read≤u.read)
    (lH : RecoveryHeight (2^A) l.read) (uH : RecoveryHeight (2^A) u.read) :
    let w:=2*A+1
    (recoverWord j l u).1.width≤backWidth w j ∧
      (recoverWord j l u).2≤1+j*recoveryBill w J := by
  intro w
  have L : l.width≤w := lv.2 _ (recovery_within lH)
  have U : u.width≤w := uv.2 _ (recovery_within uH)
  induction j generalizing l u with
  | zero =>
    exact ⟨L.trans (by simp [backWidth]; omega),by simp [recoverWord]⟩
  | succ j ih =>
    let h:=(recHead l u).1
    obtain ⟨K,N,M,C⟩:=recHead_limits l u L U
    change h.k.length≤w+2 at K
    have rcap : (recHead l u).2≤recoveryBill w J := C.trans (by unfold recoveryBill; omega)
    obtain ⟨_,_,_,S,T,Lr,Ur⟩:=recHead_read lv.1 uv.1
    obtain ⟨_,_,Lc,Uc⟩:=recHead_ok l u
    have sw : w+6≤backWidth w (j+1) := by unfold backWidth; nlinarith
    rw [recoverWord,Nat.succ_mul]; dsimp only
    by_cases hs : h.same=true
    · rw [ite_eq_left hs]; refine ⟨N.trans sw,?_⟩
      unfold recoveryBill at *; omega
    rw [ite_eq_right hs]; by_cases ht : h.hit=true
    · rw [ite_eq_left ht]; refine ⟨M.trans sw,?_⟩
      unfold recoveryBill at *; omega
    rw [ite_eq_right ht]
    let k:=⌊l.read⌋₊
    have kl : (k:ℚ)<l.read:=lt_of_le_of_ne (Nat.floor_le (zero_le_one.trans one)) (fun e => hs (S.mpr e.symm))
    have ku : u.read<(k:ℚ)+1 := lt_of_not_ge (fun e=>ht (T.mpr e))
    have pl : 0<l.read-k := sub_pos.mpr kl
    have pu : 0<u.read-k := sub_pos.mpr (kl.trans_le rank)
    have one' : 1≤h.lo.read := by rw [Lr]; apply (le_div_iff₀ pu).mpr; linarith
    have rank' : h.lo.read≤h.hi.read := by rw [Lr,Ur,one_div,one_div]; exact inv_anti₀ pl (sub_le_sub_right rank _)
    have lH' : RecoveryHeight (2^A) h.lo.read := Lr ▸ inverse_sub_nat_height uH (kl.trans_le rank) ku
    have uH' : RecoveryHeight (2^A) h.hi.read := Ur ▸ inverse_sub_nat_height lH kl (rank.trans_lt ku)
    let o:=recoverWord j h.lo h.hi; let d:=invQ o.1
    obtain ⟨ow,oc⟩:=ih (by omega) Lc Uc one' rank' lH' uH' (Lc.2 _ (recovery_within lH')) (Uc.2 _ (recovery_within uH'))
    change o.1.width≤backWidth w j at ow
    have jf : backWidth w j≤backWidth w J := Nat.mul_le_mul_right _ (by omega)
    have D:=inv_limits o.1 ow; have DG:=inv_limits o.1 (ow.trans jf)
    have a1 : d.1.width≤backWidth w j+1 := D.1
    have denom (u t : ℕ) : u+2≤backWidth u t+1 := by unfold backWidth; nlinarith
    have b : h.k.length≤backWidth w J+1 := K.trans (denom w J)
    have pC:=shiftNat_work h.k d.1 b DG.1
    have pW:=shiftNat_width h.k d.1
    change (shiftNat h.k d.1).1.width≤_ ∧ (recHead l u).2+o.2+d.2+(shiftNat h.k d.1).2+5≤_
    constructor
    · have step : backWidth w (j+1)=backWidth w j+(4*w+12) := Nat.succ_mul _ _
      apply pW.trans;rw [step];omega
    change o.2≤1+j*recoveryBill w J at oc
    have dc : d.2 ≤ invBill (backWidth w J) := DG.2
    have step : (recHead l u).2+d.2+(shiftNat h.k d.1).2+5≤recoveryBill w J :=
      Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add C dc) pC) 5
    calc (recHead l u).2+o.2+d.2+(shiftNat h.k d.1).2+5 ≤ o.2+recoveryBill w J := by omega
         _ ≤ (1+j*recoveryBill w J)+recoveryBill w J := Nat.add_le_add_right oc _
         _ = _ := Nat.add_assoc ..

#print axioms recHead_limits
#print axioms recoverWord_limits
end KiwiLean.R412.BitWork
