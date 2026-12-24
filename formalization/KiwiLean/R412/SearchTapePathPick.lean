import KiwiLean.R412.SearchTapePathSums

/-! Bellman candidate selection including its materialized winning path
and rational score. It uses exactly the published earliest-on-equality
rule, including ties on negative costs; all candidates are traversed. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {m : ℕ}

def pathSelect (x : TapeRow m) (q : List (Fin m)) :
    List (List (Fin m))→(List (Fin m)×Fraction)×ℕ
  | [] => let v:=pathTotal x q; ((q,v.1),v.2+2)
  | p::l => let r:=pathSelect x q l; let v:=pathTotal x p; let c:=leQ v.1 r.1.2
            (if c.1 then (p,v.1) else r.1,r.2+v.2+c.2+4)

theorem pathSelect_spec (x : TapeRow m) (ok : x.ok) (q : List (Fin m)) (l : List (List (Fin m))) :
    let r:=(pathSelect x q l).1
    r.1=Bellman.pick x.point q l ∧ CertifiedTape r.2 ∧ r.2.read=cost x.point r.1 := by
  induction l with
  | nil => exact ⟨rfl,pathTotal_spec x ok q⟩
  | cons p l ih =>
    let r:=(pathSelect x q l).1
    let v:=(pathTotal x p).1
    change r.1=Bellman.pick x.point q l ∧ CertifiedTape r.2 ∧ r.2.read=cost x.point r.1 at ih
    have V:=pathTotal_spec x ok p
    have H:=leQ_read V.1.1 ih.2.1.1
    change (leQ v r.2).1=true ↔ v.read≤r.2.read at H
    rw [show v.read=cost x.point p from V.2,ih.2.2,ih.1] at H
    cases t : (leQ v r.2).1 with
    | false =>
      have lt : ¬cost x.point p≤cost x.point (Bellman.pick x.point q l) :=
        fun z=>by have :=H.mpr z; simp [t] at this
      simpa only [pathSelect,show (leQ (pathTotal x p).1 (pathSelect x q l).1.2).1=false from t,
        Bool.false_eq_true,ite_false,Bellman.pick,lt] using ih
    | true =>
      simp only [pathSelect,show (leQ (pathTotal x p).1 (pathSelect x q l).1.2).1=true from t,
        ite_true,Bellman.pick,H.mp t]
      exact ⟨trivial,V⟩

def onePathBill (m s L : ℕ) := 2+L*(2*m+qUnit (pathWidth s L)+6)
def pathsBill (m s L : ℕ) :=
  let w:=pathWidth s L
  onePathBill m s L+(qUnit w+5*(3*w+2)+7)+4

theorem pathSelect_work {s L} (x : TapeRow m) (ok : x.ok) (short : ∀j,Short s (x.point j))
    (q : List (Fin m)) (l : List (List (Fin m))) (Q : q.length≤L) (len : ∀p∈l,p.length≤L) :
    (pathSelect x q l).2≤onePathBill m s L+2+l.length*pathsBill m s L := by
  let w:=pathWidth s L
  have P (p : List (Fin m)) (hp : p.length≤L) : (pathTotal x p).2≤onePathBill m s L :=
    (pathTotal_work x ok short p hp).trans (Nat.add_le_add_left (Nat.mul_le_mul_right _ hp) 2)
  induction l with
  | nil => simpa [pathSelect] using Nat.add_le_add_right (P q Q) 2
  | cons p l ih =>
    have tail (r) (hr : r∈l):=len r (List.mem_cons_of_mem _ hr)
    have old := ih tail
    let z:=(pathSelect x q l).1
    have S:=pathSelect_spec x ok q l
    change z.1=Bellman.pick x.point q l ∧ CertifiedTape z.2 ∧ z.2.read=cost x.point z.1 at S
    have loc:=((Bellman.pick_spec x.point q l).1)
    rw [←S.1,List.mem_cons] at loc
    have zl : z.1.length≤L := loc.elim (fun h=>h ▸ Q) (tail _)
    have pl := len p (by simp)
    have V:=pathTotal_spec x ok p
    have a : (pathTotal x p).1.width≤w := V.1.2 _ (V.2 ▸ path_window x.point short p pl)
    have b : z.2.width≤w := S.2.1.2 _ (S.2.2 ▸ path_window x.point short z.1 zl)
    have C:=leQ_work _ _ a b
    change (pathSelect x q l).2+(pathTotal x p).2+(leQ _ z.2).2+4≤onePathBill m s L+2+(l.length+1)*pathsBill m s L
    rw [Nat.succ_mul]; have Vw:=P p pl
    change _≤onePathBill m s L+2+(l.length*pathsBill m s L+
      (onePathBill m s L+(qUnit w+5*(3*w+2)+7)+4))
    omega

#print axioms pathSelect_spec
#print axioms pathSelect_work
end KiwiLean.R412.BitWork
