import KiwiLean.R412.SearchTapeLexCells
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {r m:ℕ}
attribute [local irreducible] minWord ExactLP.minimize unitWord
theorem sweepWords_state (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (s : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs)
    (l : List (Fin m)) :
    let z:=(sweepWords ps s l rs).1
    z.length=l.length ∧ (∀p∈z,CertifiedTape p.2) ∧
      ∀i,(pickWord i z).1.read=ExactLP.sweep P (ps.map Prod.fst) s l (rs.map entered) i := by
  induction l generalizing rs with
  | nil=>exact ⟨rfl,by simp [sweepWords],fun _=>bitsOf_read _⟩
  | cons i l ih =>
    let u:=unitWord i; let k:=minWord ps rs u.1 s;let locks:List (Inequality m):=⟨k.1,u.1⟩::rs
    let z:=sweepWords ps s l locks
    have U:u.1.ok:=unitWord_ok i;have E:u.1.point=ExactLP.unit i:=unitWord_read i
    obtain ⟨K,V⟩:=minWord_read P ps rs u.1 s base ok bok U
    change CertifiedTape k.1 at K
    let y:=ExactLP.minimize P (ps.map Prod.fst) s (rs.map entered) (ExactLP.unit i)
    have val:k.1.read=y:=V.trans (congrArg (ExactLP.minimize P (ps.map Prod.fst) s (rs.map entered)) E)
    have B:fitBank locks:=by
      intro p hp;rcases List.mem_cons.mp hp with rfl|hr
      · exact ⟨K,U⟩
      exact bok p hr
    obtain ⟨Z,O,A⟩:=ih locks B
    have lck:locks.map entered=(ExactLP.unit i,y)::rs.map entered:=by
      change (u.1.point,k.1.read)::rs.map entered=_;rw [E,val]
    have earlier:(fun j=>(pickWord j z.1).1.read)=ExactLP.sweep P (ps.map Prod.fst) s l ((ExactLP.unit i,y)::rs.map entered):=by
      rw [←lck];exact funext A
    refine ⟨congrArg Nat.succ Z,pickWord_cons_ok i k.1 z.1 K O,?_⟩
    intro j
    change (pickWord j ((i,k.1)::z.1)).1.read=Function.update (ExactLP.sweep P (ps.map Prod.fst) s l ((ExactLP.unit i,y)::rs.map entered)) i y j
    rw [pickWord_cons_read,earlier,val]
#print axioms sweepWords_state
end KiwiLean.R412.BitWork
