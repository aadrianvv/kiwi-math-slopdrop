import KiwiLean.R412.SearchTapeUpdate
import KiwiLean.R412.LPPerceptron

/-! First violated row and a complete perceptron pass on stored binary
arrays. The first matching row object is returned with its name, rather
than reevaluating an implicitly composed row function after the search. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork

open Adaptive Adaptive.Rescale
variable {ι : Type} {m : ℕ}

def firstRow (x : TapeRow m) : List (ι×TapeRow m) → Option (ι×TapeRow m)×ℕ
  | [] => (none,1)
  | p::l => let h := badTest p.2 x
            if h.1 then (some p,h.2+2) else
            let t := firstRow x l; (t.1,h.2+t.2+3)

theorem firstRow_mem (x : TapeRow m) (l : List (ι×TapeRow m)) {p : ι×TapeRow m}
    (h : (firstRow x l).1=some p) : p∈l := by
  induction l with
  | nil => simp [firstRow] at h
  | cons q l ih =>
    rw [firstRow] at h; split at h
    · exact List.mem_cons.mpr (.inl (Option.some.inj h).symm)
    exact List.mem_cons_of_mem _ (ih h)

def AlignedRows (a : ι→Point m) (ls : List (ι×TapeRow m)) :=
  ∀p∈ls,p.2.point=a p.1 ∧ p.2.ok

theorem firstRow_name (a : ι→Point m) (ls : List (ι×TapeRow m))
    (rows : AlignedRows a ls) (x : TapeRow m) :
    (firstRow x ls).1.map Prod.fst=bad a (ls.map Prod.fst) x.point := by
  induction ls with
  | nil => rfl
  | cons p l ih =>
    have H := (rows p (by simp)).1
    have I := ih (fun q hq => rows q (List.mem_cons_of_mem _ hq))
    have test := badTest_read p.2 x
    rw [H] at test
    cases b : (badTest p.2 x).1
    · have hnot : ¬dot (a p.1) x.point≤0 := fun t => by have := test.mpr t; simp [b] at this
      simpa only [firstRow,b,Bool.false_eq_true,ite_false,List.map_cons,bad,List.find?_cons,
        decide_eq_false hnot] using I
    have hyes := test.mp b
    simp [firstRow,b,bad,hyes]

theorem firstRow_cost (x : TapeRow m) (ls : List (ι×TapeRow m)) (P : ℕ)
    (test : ∀p∈ls,(badTest p.2 x).2≤P) : (firstRow x ls).2≤1+ls.length*(P+4) := by
  induction ls with
  | nil => simp [firstRow]
  | cons p l ih =>
    have me : (badTest p.2 x).2≤P := test p (by simp)
    have tail := ih (fun q hq => test q (List.mem_cons_of_mem _ hq))
    rw [firstRow,List.length_cons,show (l.length+1)*(P+4)=l.length*(P+4)+(P+4) from Nat.succ_mul ..]
    split <;> dsimp only <;> omega

def passTape (ls : List (ι×TapeRow m)) : ℕ→(TapeRow m×List ι)×ℕ
  | 0 => let z := zrow m; ((z.1,[]),z.2+1)
  | j+1 =>
    let t := passTape ls j
    let h := firstRow t.1.1 ls
    match h.1 with
    | none => (t.1,t.2+h.2+2)
    | some p => let z := addRow p.2 t.1.1; ((z.1,p.1::t.1.2),t.2+h.2+z.2+4)

theorem pass_read (a : ι→Point m) (ls : List (ι×TapeRow m)) (rows : AlignedRows a ls) (k : ℕ) :
    let p := (passTape ls k).1
    p.1.ok ∧ p.1.point=(run a (ls.map Prod.fst) k).1 ∧ p.2=(run a (ls.map Prod.fst) k).2 := by
  induction k with
  | zero => exact ⟨zrow_ok,zrow_read,rfl⟩
  | succ k ih =>
    let p := (passTape ls k).1
    change p.1.ok ∧ p.1.point=_ ∧ p.2=_ at ih
    let b := firstRow p.1 ls
    have H := firstRow_name a ls rows p.1
    change b.1.map Prod.fst=bad a (ls.map Prod.fst) p.1.point at H
    rw [ih.2.1] at H
    rw [passTape,run,←H]
    cases hb : b.1 with
    | none =>
      simp only [Option.map_none]
      exact ih
    | some q =>
      simp only [Option.map_some]
      have hq := rows q (firstRow_mem p.1 ls hb)
      exact ⟨addRow_ok q.2 p.1,(addRow_read _ _ hq.2 ih.1).trans (congrArg₂ (·+·) hq.1 ih.2.1),
        congrArg (q.1::·) ih.2.2⟩

#print axioms firstRow_name
#print axioms firstRow_cost
#print axioms pass_read
end KiwiLean.R412.BitWork
