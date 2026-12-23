import KiwiLean.R412.SearchTapeExactValue
import KiwiLean.R412.SearchTapeLocks

/-! Complete scalar minimization through the bitwise LP gate at every
actual bisection point, including materialization of the objective lock
and use of the same printed order on old and newly locked rows. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m r : ℕ}

def unscaleWord (k : ℕ) (x : Fraction) :=
  let d:=addQ x (bitsOf (-3)); let z:=mulQ d.1 (integral (highBit k))
  (z.1,d.2+z.2+2*k+5)

attribute [local irreducible] addQ mulQ exactWord gateWith

theorem unscaleWord_spec (s : ℕ) {x : Fraction} (h : x.valid) :
    CertifiedTape (unscaleWord (s+m) x).1 ∧
    (unscaleWord (s+m) x).1.read=ExactLP.unscale m s x.read := by
  refine ⟨certified_product (addQ x (bitsOf (-3))).1 (integral (highBit (s+m))),?_⟩
  change (mulQ _ _).1.read=_
  rw [mulQ_read,addQ_read h (bitsOf_valid _),bitsOf_read,integral_read,highBit_num]
  simp [ExactLP.unscale,sub_eq_add_neg]

def unscaleBill (k w : ℕ) := qUnit (w+3)+qUnit (3*(w+3)+2+k+1)+2*k+5

theorem unscaleWord_work (k w : ℕ) (x : Fraction) (h : x.width≤w) :
    (unscaleWord k x).2≤unscaleBill k w := by
  let d:=addQ x (bitsOf (-3))
  have C : (bitsOf (-3)).width≤w+3 := (by decide : (bitsOf (-3)).width≤3).trans (by omega)
  have X : x.width≤w+3 := h.trans (by omega)
  have ac:=addQ_work x (bitsOf (-3)) X C
  have dw : d.1.width≤3*(w+3)+2 := raw_sum_width X C
  have S : (integral (highBit k)).width≤k+1 := by rw [integral_width,highBit_width]; omega
  have mc:=mulQ_work d.1 (integral (highBit k)) (w:=3*(w+3)+2+k+1) (by omega) (by omega)
  change d.2≤_ at ac
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add ac mc) _) _

def testFace (ps : List (Fin r×Inequality m)) (rs : List (Inequality m)) (c : TapeRow m) (s : ℕ) (x : Fraction) :=
  let u:=unscaleWord (s+m) x
  let d : Inequality m:=⟨u.1,c⟩
  let k:=gateWith (rs.length+1) d ps (d::rs) (ExactLP.queryBits m r s)
  (k.1,u.2+k.2+2*rs.length+5)

theorem testFace_read (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (c : TapeRow m) (s : ℕ) (x : Fraction) (px : x.valid)
    (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs) (co : c.ok) :
    (testFace ps rs c s x).1=ExactLP.test P (ps.map Prod.fst) s (rs.map entered) c.point x.read := by
  let u:=unscaleWord (s+m) x; let d : Inequality m:=⟨u.1,c⟩
  let a : ExactLP.Locks m:=(c.point,ExactLP.unscale m s x.read)::rs.map entered
  have ⟨uo,ur⟩:=unscaleWord_spec (m:=m) s px
  have names : (d::rs).map entered=a := by simp [a,d,entered,u,ur]
  have F : fitBank (d::rs) := by
    intro v hv; rcases List.mem_cons.mp hv with rfl|e
    · exact ⟨uo,co⟩
    exact bok v e
  have G:=gateWith_read P ps (d::rs) d base ok F a names (rs.length+1)
    (by simp [a]) (ExactLP.queryBits m r s)
  simpa only [testFace,ExactLP.test,Fintype.card_fin,d,a,u] using G

def testFaceBill (m r p a s : ℕ) :=
  unscaleBill (s+m) (ExactLP.depth (ExactLP.valueBits m r s)+4)+
    lockBill m r p (a+1) (ExactLP.queryBits m r s)+2*a+5

theorem testFace_work (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (c : TapeRow m) (s : ℕ) (x : Fraction)
    (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs) (co : c.ok)
    (hb : P.bits s) (hr : ExactLP.FitBits (rs.map entered) (ExactLP.queryBits m r s))
    (hc : ∀j,Short s (c.point j)) (xc : CertifiedTape x)
    (xs : Short (ExactLP.depth (ExactLP.valueBits m r s)+3) x.read) :
    (testFace ps rs c s x).2≤testFaceBill m r ps.length rs.length s := by
  let u:=unscaleWord (s+m) x; let d : Inequality m:=⟨u.1,c⟩
  let a : ExactLP.Locks m:=(c.point,ExactLP.unscale m s x.read)::rs.map entered
  let b:=ExactLP.queryBits m r s
  have B : s≤b := ExactLP.query_ge ..
  have ⟨uo,ur⟩:=unscaleWord_spec (m:=m) s xc.1
  have names : (d::rs).map entered=a := by simp [a,d,entered,u,ur]
  have F : fitBank (d::rs) := by
    intro v hv; rcases List.mem_cons.mp hv with rfl|e
    · exact ⟨uo,co⟩
    exact bok v e
  have fit : ExactLP.FitBits a b := by
    intro z hz; rcases List.mem_cons.mp hz with rfl|e
    · exact ⟨ExactLP.unscale_short xs,fun j=>(hc j).mono B⟩
    exact hr z e
  have fp : P.bits b := fun i=>⟨(hb i).1.mono B,fun j=>((hb i).2 j).mono B⟩
  have K:=gateWith_work P ps (d::rs) d base ok F a names (rs.length+1) (by simp [a]) b (ExactLP.locked_bits fp fit)
  have W := unscaleWord_work (s+m) (ExactLP.depth (ExactLP.valueBits m r s)+4) x (xc.2 _ xs.within)
  change u.2≤_ at W; exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add W K) _) _

def minWord (ps : List (Fin r×Inequality m)) (rs : List (Inequality m)) (c : TapeRow m) (s : ℕ) :=
  let z:=exactWord (testFace ps rs c s) (ExactLP.valueBits m r s); let x:=unscaleWord (s+m) z.1
  (x.1,z.2+x.2+3)

theorem minWord_read (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (c : TapeRow m) (s : ℕ)
    (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs) (co : c.ok) :
    CertifiedTape (minWord ps rs c s).1 ∧
      (minWord ps rs c s).1.read=ExactLP.minimize P (ps.map Prod.fst) s (rs.map entered) c.point := by
  let test:=ExactLP.test P (ps.map Prod.fst) s (rs.map entered) c.point
  have H:= exactWord_read test (testFace ps rs c s) (fun u h=>testFace_read P ps rs c s u h.1 base ok bok co)
    (ExactLP.valueBits m r s)
  refine ⟨(unscaleWord_spec (m:=m) s H.1.1).1,?_⟩
  change (unscaleWord _ _).1.read=_
  rw [(unscaleWord_spec (m:=m) s H.1.1).2,H.2]; simp [ExactLP.minimize,test]

#print axioms testFace_read
#print axioms testFace_work
#print axioms minWord_read
end KiwiLean.R412.BitWork
