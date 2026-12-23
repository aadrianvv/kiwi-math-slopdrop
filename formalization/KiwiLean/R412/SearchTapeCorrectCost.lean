import KiwiLean.R412.SearchTapeCorrect
import KiwiLean.R412.LPCountedOracle
import KiwiLean.R412.SearchTapeOracle

/-! No caller-supplied trajectory size. Each correction starts from the
existing reachable-position certificate in the real search; its invariant
also bounds every temporary sign and dot on a failed correction. -/
set_option autoImplicit false
set_option maxHeartbeats 180000
namespace KiwiLean.R412.BitWork
open Adaptive
open Adaptive.ExactLP (targetBits directionBits width total Position Ledger)
variable {m r b A C : ℕ}

def innerWidth (m r b A : ℕ) :=
  solutionBits m r b A+1+targetBits (solutionBits m r b A) A+width m r b A+vertexBits m r b+1+
    (4096*m*A^2+2)+(256*A^2+2)+5

def correctBill (m r p b A K : ℕ) :=
  let w:=innerWidth m r b A
  let c:=3*scalarWidth w m+2+w
  crossBill m (w+1)+oracleBill m r p b w K+gapBill' m w+
    (qUnit c+5*(3*c+2)+7)+moveBill m (w+1)+7

theorem bounded_inner_step (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (ok : inputOK ps) (base : HoldsRows P ps) (all : ∀j,j∈ps.map Prod.fst)
    (box : P.box) (hb : P.bits b) (K : ℕ)
    (power : ∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (H : Ledger P.feasible (ExactLP.oracle P (ps.map Prod.fst) b)
      (ExactLP.countedOracle P (ps.map Prod.fst) b) r b A C)
    (x z : TapeRow m) (xo : x.ok) (zo : z.ok) {j : ℕ} (X : Position P.feasible r b A j x.point)
    (jv : j≤total m A) (Z : Coeffs z (targetBits (solutionBits m r b A) A)) :
    let tol:=(recipSmall (256*A^2)).1; let step:=(recipSmall (4096*m*A^2)).1
    let oracle:=oracleWords ps b
    let y:=(correctStep oracle tol step z x).1
    (correctStep oracle tol step z x).2≤correctBill m r ps.length b A K ∧ y.2.ok ∧
      (y.1=false → Position P.feasible r b A (j+1) y.2.point) := by
  intro tol step oracle y
  let w:=innerWidth m r b A
  have E : Coeffs x (solutionBits m r b A+1) := X.bits H jv
  have xx : Coeffs x w := fun i=>(E i).mono (by dsimp only [w,innerWidth]; omega)
  have zz : Coeffs z w := fun i=>(Z i).mono (by dsimp only [w,innerWidth]; omega)
  let d:=deltaRow x z; let v:=oracle d.1; let g:=gapWords x d.1 v.1; let f:=leQ g.1 tol
  obtain ⟨do',de⟩:=deltaRow_spec x z xo zo
  have dd' : Coeffs d.1 (width m r b A) := by
    intro i; rw [de]; exact ExactLP.direction_short E Z i
  have dd : Coeffs d.1 w:=fun i=>(dd' i).mono (by dsimp only [w,innerWidth]; omega)
  obtain ⟨vo,ve⟩:=oracleWords_read P ps d.1 b base ok do'
  have enc := H.encoding d.1.point
  have vb := H.oracle.bounded _ (H.oracle.feasible d.1.point)
  have vv : Coeffs v.1 w := by
    intro i; rw [ve]
    exact (ExactLP.encoded_short enc vb i).mono (by dsimp only [w,innerWidth]; omega)
  have tw : tol.width≤w := (recipSmall_work _).1.trans (by dsimp only [w,innerWidth]; omega)
  have st : step.width≤w := (recipSmall_work _).1.trans (by dsimp only [w,innerWidth]; omega)
  have DC:=deltaRow_work x z (w+1) (xx.windows xo) (zz.windows zo)
  have VC:=oracleWords_work P ps d.1 b w K base ok do' all box hb ⟨x.point,X.feasible⟩ dd power
  have ⟨gw,gf⟩:=gapWords_limits x d.1 v.1 w xo do' vo xx dd vv
  let c:=3*scalarWidth w m+2+w
  change g.1.width≤3*scalarWidth w m+2 at gw
  have FC:=leQ_work g.1 tol (w:=c) (gw.trans (Nat.le_add_right _ w)) (tw.trans (Nat.le_add_left w _))
  have MY:=moveWords_work x v.1 step (w+1) (xx.windows xo) (vv.windows vo) (st.trans (Nat.le_succ _))
  have fields : CorrectFields oracle (ExactLP.oracle P (ps.map Prod.fst) b) A tol step :=
    ⟨fun u h=>oracleWords_read P ps u b base ok h,(reciprocals m A).2.1,(reciprocals m A).2.2,(recipSmall_read _).1.1⟩
  have ⟨_,yo,ey⟩:=correctStep_exact fields z x zo xo
  refine ⟨?_,yo,?_⟩
  · change d.2+v.2+g.2+f.2+(moveWords x v.1 step).2+7≤correctBill m r ps.length b A K
    exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add DC VC) gf) FC) MY) 7
  intro e; rw [ey e]; exact X.step H _

theorem bounded_correction (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (ok : inputOK ps) (base : HoldsRows P ps) (all : ∀j,j∈ps.map Prod.fst)
    (box : P.box) (hb : P.bits b) (K : ℕ)
    (power : ∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (H : Ledger P.feasible (ExactLP.oracle P (ps.map Prod.fst) b)
      (ExactLP.countedOracle P (ps.map Prod.fst) b) r b A C)
    (x z : TapeRow m) (xo : x.ok) (zo : z.ok) {j : ℕ} (X : Position P.feasible r b A j x.point)
    (f : ℕ) (jv : j+f≤total m A) (Z : Coeffs z (targetBits (solutionBits m r b A) A)) :
    let tol:=(recipSmall (256*A^2)).1; let step:=(recipSmall (4096*m*A^2)).1
    let oracle:=oracleWords ps b
    (correctWords oracle tol step z f x).2≤1+f*(correctBill m r ps.length b A K+3) := by
  intro tol step oracle
  induction f generalizing j x with
  | zero=>simp [correctWords]
  | succ f ih=>
    let y:=correctStep oracle tol step z x
    obtain ⟨yc,yo,pos⟩:=bounded_inner_step P ps ok base all box hb K power H x z xo zo X (by omega) Z
    change y.2≤correctBill m r ps.length b A K at yc
    rw [correctWords,Nat.succ_mul]; dsimp only
    by_cases h : y.1.1=true
    · rw [ite_eq_left h]; change y.2+2≤_; omega
    rw [ite_eq_right h]
    have q:=ih y.1.2 yo (pos (Bool.eq_false_iff.mpr h)) (by omega)
    change y.2+(correctWords oracle tol step z f y.1.2).2+3≤_; omega

#print axioms bounded_correction
end KiwiLean.R412.BitWork
