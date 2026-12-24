import KiwiLean.R412.SearchTapeFiniteGate
import KiwiLean.R412.LPMinimize

/-! Indexed row bank for every bisection test. New face rows are *stored*
canonical coefficient arrays, not functions evaluated at unit cost. Its
length parameter is determined by the actual bank. The pure semantic
face list occurs only in proofs. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
open Adaptive.ExactLP (Row)
variable {m r : ℕ}

def lockEq (t : ℕ) : Row (Fin r ⊕ Fin t) m→Row (Fin r ⊕ Fin t) m→Bool×ℕ
  | .inl (.inl a),.inl (.inl b) => let z:=idxEq a b; (z.1,z.2+3)
  | .inl (.inr a),.inl (.inr b) => let z:=idxEq a b; (z.1,z.2+3)
  | .inr (.inl a),.inr (.inl b) => let z:=idxEq a b; (z.1,z.2+3)
  | .inr (.inr a),.inr (.inr b) => let z:=idxEq a b; (z.1,z.2+3)
  | _,_ => (false,3)

theorem lockEq_spec (t : ℕ) (a b : Row (Fin r ⊕ Fin t) m) :
    ((lockEq t a b).1=true ↔ a=b) ∧ (lockEq t a b).2≤2*(r+t+m+1)+5 := by
  rcases a with (a|a)|(a|a) <;> rcases b with (b|b)|(b|b)
  all_goals
    constructor
    · first | (simp [lockEq,Fin.ext_iff];done) | simpa [lockEq,Fin.ext_iff] using (idxEq_spec a.val b.val).1
    · dsimp only [lockEq];first | omega | (have H:=(idxEq_spec a.val b.val).2;have I:=a.isLt;omega)

def entered (x : Inequality m) := (x.row.point,x.rhs.read)

def fitBank (rs : List (Inequality m)) : Prop := ∀a∈rs,CertifiedTape a.rhs ∧ a.row.ok

def lockedRows (t : ℕ) (d : Inequality m) (ps : List (Fin r×Inequality m)) (rs : List (Inequality m)) :=
  let old:=gather (fun p=>(((Sum.inl p.1 : Fin r ⊕ Fin t),p.2),2)) ps
  let fresh:=gather (fun j : Fin t=>let u:=walkAt d rs j; (((Sum.inr j : Fin r ⊕ Fin t),u.1),u.2+3)) (List.finRange t)
  (old.1++fresh.1,old.2+fresh.2+ps.length+(t+1)*(t+2)+5)

theorem lockedRows_len (t : ℕ) (d : Inequality m) (ps : List (Fin r×Inequality m)) (rs : List (Inequality m)) :
    (lockedRows t d ps rs).1.length=ps.length+t := by
  simp [lockedRows,gather_rows]

theorem lockedRows_fee (t : ℕ) (d : Inequality m) (ps : List (Fin r×Inequality m)) (rs : List (Inequality m)) :
    (lockedRows t d ps rs).2≤(1+ps.length*5)+(1+t*(2*rs.length+8))+ps.length+(t+1)*(t+2)+5 := by
  let old:=gather (fun p : Fin r×Inequality m=>(((Sum.inl p.1 : Fin r ⊕ Fin t),p.2),2)) ps
  have C : old.2≤1+ps.length*5 := gather_cost _ _ 2 (by simp)
  have F:=gather_cost (fun j : Fin t=>let u:=walkAt d rs j; (((Sum.inr j : Fin r ⊕ Fin t),u.1),u.2+3))
    (List.finRange t) (2*rs.length+5) (fun j _=> Nat.add_le_add_right (walkAt_cost ..) 3)
  rw [List.length_finRange] at F
  let fresh:=gather (fun j : Fin t=>let u:=walkAt d rs j; (((Sum.inr j : Fin r ⊕ Fin t),u.1),u.2+3)) (List.finRange t)
  change fresh.2≤1+t*(2*rs.length+8) at F
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add C F) _) _) 5

theorem lockedRows_spec (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (d : Inequality m) (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs)
    (a : ExactLP.Locks m) (names : rs.map entered=a) :
    let l:=(lockedRows a.length d ps rs).1
    HoldsRows (ExactLP.locked P a) l ∧ inputOK l ∧ l.map Prod.fst=ExactLP.indices (ps.map Prod.fst) a := by
  intro l
  have sz : a.length=rs.length := by simp [←names]
  have fetch (j : Fin a.length) : entered (walkAt d rs j).1=a.get j := by
    rw [walkAt_read _ _ _ (j.isLt.trans_le sz.le)]
    subst a; simp [List.get_eq_getElem]
  have inside (j : Fin a.length) : (walkAt d rs j).1∈rs := by
    rw [walkAt_read _ _ _ (j.isLt.trans_le sz.le)]; exact List.getElem_mem ..
  refine ⟨?_,?_,?_⟩
  · intro p hp
    change p∈(lockedRows ..).1 at hp
    simp only [lockedRows,gather_rows,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨v,hv,rfl⟩|⟨j,_,rfl⟩
    · exact base v hv
    have H:=fetch j
    exact ⟨congrArg Prod.snd H,congrArg Prod.fst H,(bok _ (inside j)).1.1⟩
  · intro p hp
    change p∈(lockedRows ..).1 at hp
    simp only [lockedRows,gather_rows,List.mem_append,List.mem_map] at hp
    rcases hp with ⟨v,hv,rfl⟩|⟨j,_,rfl⟩
    · exact ok v hv
    exact bok _ (inside j)
  simp [l,lockedRows,gather_rows,ExactLP.indices,List.map_map,Function.comp_def]

def gateWith (t : ℕ) (d : Inequality m) (ps : List (Fin r×Inequality m)) (rs : List (Inequality m)) (s : ℕ) :=
  let rows:=lockedRows t d ps rs; let u:=digitalDecision (lockEq t) rows.1 (r+t) s
  (u.1,rows.2+u.2+t+5)

theorem gateWith_read (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (d : Inequality m) (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs)
    (a : ExactLP.Locks m) (names : rs.map entered=a) (t : ℕ) (len : t=a.length) (s : ℕ) :
    (gateWith t d ps rs s).1=ExactLP.decision (ExactLP.locked P a) (ExactLP.indices (ps.map Prod.fst) a) s := by
  subst t
  let l:=(lockedRows a.length d ps rs).1
  obtain ⟨L,_,O⟩:=lockedRows_spec P ps rs d base ok bok a names
  have H:=digitalDecision_read (ExactLP.locked P a) l L (lockEq a.length) (fun i j=>(lockEq_spec _ i j).1) s
  change l.map Prod.fst=ExactLP.indices (ps.map Prod.fst) a at O
  rw [←O];simpa only [gateWith,Fintype.card_sum,Fintype.card_fin] using H

def lockBill (m r p t s : ℕ) :=
  ((1+p*5)+(1+t*(2*t+8))+p+(t+1)*(t+2)+5)+digitalBill m (p+t) (r+t) s (2*(r+t+m+1)+5)+t+5

theorem gateWith_work (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (d : Inequality m) (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs)
    (a : ExactLP.Locks m) (names : rs.map entered=a) (t : ℕ) (len : t=a.length) (s : ℕ)
    (f : (ExactLP.locked P a).bits s) :
    (gateWith t d ps rs s).2≤lockBill m r ps.length t s := by
  subst t
  let l:=(lockedRows a.length d ps rs).1
  obtain ⟨L,ok',_⟩:=lockedRows_spec P ps rs d base ok bok a names
  have H:=digitalDecision_work (ExactLP.locked P a) l L ok' (2*(r+a.length+m+1)+5) s f (lockEq a.length)
    (fun i j=>(lockEq_spec _ i j).1) (fun i j=>(lockEq_spec _ i j).2)
  have F:=lockedRows_fee a.length d ps rs
  have sz : rs.length=a.length := by simp [←names]
  simp only [Fintype.card_sum,Fintype.card_fin,show l.length=ps.length+a.length from lockedRows_len ..] at H
  rw [sz] at F
  exact Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add F H) _) 5

#print axioms lockedRows_spec
#print axioms gateWith_read
#print axioms gateWith_work
end KiwiLean.R412.BitWork
