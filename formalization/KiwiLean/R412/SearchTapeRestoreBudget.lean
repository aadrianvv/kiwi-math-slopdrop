import KiwiLean.R412.SearchTapeAdaptiveRun
import KiwiLean.R412.SearchTapeCorrectCost

/-! The global trajectory invariant pays for the actual rational
separating shift and *every executed* correction. The polynomial is in
the original LP and graph parameters, not in an assumed returned point. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive Adaptive.ExactLP
variable {m r b A C:ℕ}

def shiftWidth (m r b A:ℕ):=solutionBits m r b A+2+(A+1)+(8*A^2+2)
def restoreBill (m r p b A K:ℕ):=
  recipBill (8*A^2)+targetBill m (shiftWidth m r b A)+recipBill (256*A^2)+recipBill (4096*m*A^2)+
    (1+inner m A*(correctBill m r p b A K+3))+10*(m+A+inner m A+2)^2+7

theorem restoreCut_fee (P:System (Fin r) m) (ps:List (Fin r×Inequality m)) (ok:inputOK ps) (base:HoldsRows P ps)
    (all:∀i,i∈ps.map Prod.fst) (box:P.box) (hb:P.bits b) (K:ℕ)
    (power:∀m r p a s,minBill m r p a s≤(m+r+p+a+s+2)^K)
    (H:Ledger P.feasible (oracle P (ps.map Prod.fst) b) (countedOracle P (ps.map Prod.fst) b) r b A C)
    (x a:TapeRow m) (xo:x.ok) (ao:a.ok) (aw:Coeffs a A) {j}
    (X:Position P.feasible r b A j x.point) (lim:j+inner m A≤total m A) :
    (restoreCut ps b A x a).2≤restoreBill m r ps.length b A K ∧
      ∀v∈(restoreCut ps b A x a).1,Position P.feasible r b A (j+inner m A) v.point := by
  let w:=shiftWidth m r b A
  let v:=recipSmall (8*A^2);let z:=shiftWords x a v.1
  let t:=recipSmall (256*A^2);let d:=recipSmall (4096*m*A^2)
  have short:Coeffs x (solutionBits m r b A+1):=X.bits H (by omega)
  have S:=shiftWords_spec x a v.1 xo
  have E:z.1.point=target x.point a.point A:=S.2.trans (by rw [(reciprocals m A).1];rfl)
  have Z:Coeffs z.1 (targetBits (solutionBits m r b A) A):=by intro i;change Short _ (z.1.point i);rw [E];exact target_short short aw i
  have Kz:=bounded_correction P ps ok base all box hb K power H x z.1 xo S.1 X (inner m A) lim Z
  have V:=recipSmall_work (8*A^2);have T:=recipSmall_work (256*A^2);have D:=recipSmall_work (4096*m*A^2)
  have sw:=shiftWords_work x a v.1 w ((short.windows xo).raise (by dsimp only [w,shiftWidth];omega))
    ((aw.windows ao).raise (by dsimp only [w,shiftWidth];omega)) (V.1.trans (by dsimp only [w,shiftWidth];omega))
  refine ⟨?_,?_⟩
  · exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add
      (Nat.add_le_add V.2 sw) T.2) D.2) Kz) _) 7
  intro u hu
  have G:=restoreCut_read P ps b A base ok x a xo
  have rv:(restoreCut ps b A x a).1=some u:=Option.mem_def.mp hu
  have CE:correct (oracle P (ps.map Prod.fst) b) A (target x.point a.point A) (inner m A) x.point=some u.point :=
    G.1.symm.trans (congrArg (Option.map TapeRow.point) rv)
  exact (correct_charge H X lim (target_short short aw)).2.2 _ CE

#print axioms restoreCut_fee
end KiwiLean.R412.BitWork
