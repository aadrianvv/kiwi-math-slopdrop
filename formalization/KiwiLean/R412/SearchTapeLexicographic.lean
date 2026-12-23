import KiwiLean.R412.SearchTapeMinimumBudget
import KiwiLean.R412.LPLexicographic

/-! Emit and retain the actual minimizing coordinate values. Reading the
first entry with a coordinate reproduces function-update order even if
the supplied coordinate sweep repeats an address. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open Adaptive
variable {r m : ℕ}

def unitWord (i : Fin m) := tabulate fun j:Fin m=>
  let t:=idxEq j i
  (if t.1 then bitsOf 1 else bitsOf 0,t.2+3)

theorem unitWord_read (i : Fin m) : (unitWord i).1.point=ExactLP.unit i := by
  funext j; unfold TapeRow.point unitWord; rw [fetch_tabulate]
  by_cases e : j=i
  · have H:=(idxEq_spec j i).1.mpr (congrArg Fin.val e)
    simp [H,ExactLP.unit,e,bitsOf_read]
  have H : (idxEq j i).1=false := Bool.eq_false_iff.mpr (fun z=>e (Fin.ext ((idxEq_spec j i).1.mp z)))
  simp [H,ExactLP.unit,e,bitsOf_read]

theorem unitWord_ok (i : Fin m) : (unitWord i).1.ok := by
  intro j; unfold unitWord; rw [fetch_tabulate]; split <;> exact certified_bits _

theorem unitWord_fee (i : Fin m) : (unitWord i).2≤1+m*(2*m+8)+(m+1)*(m+2)+3 := by
  apply tabulate_work _ (2*m+5)
  intro j; change (idxEq j i).2+3≤_; have K:=(idxEq_spec j i).2; have := j.isLt; omega

def sweepWords (ps : List (Fin r×Inequality m)) (s : ℕ) :
    List (Fin m)→List (Inequality m)→List (Fin m×Fraction)×ℕ
  | [],_ => ([],1)
  | i::z,rs =>
      let u:=unitWord i; let k:=minWord ps rs u.1 s
      let v:=sweepWords ps s z (⟨k.1,u.1⟩::rs)
      ((i,k.1)::v.1,u.2+k.2+v.2+5)

def pickWord (i : Fin m) : List (Fin m×Fraction)→Fraction×ℕ
  | [] => (bitsOf 0,1)
  | (j,x)::t => let e:=idxEq i j
                 if e.1 then (x,e.2+2) else let z:=pickWord i t; (z.1,e.2+z.2+3)

theorem pickWord_cost (i : Fin m) (l : List (Fin m×Fraction)) :
    (pickWord i l).2≤1+l.length*(2*m+5) := by
  induction l with
  | nil=>simp [pickWord]
  | cons p l ih =>
    rcases p with ⟨j,x⟩; have ee:=(idxEq_spec i j).2; have := i.isLt
    rw [pickWord,List.length_cons,Nat.succ_mul]; dsimp only; split <;> omega

theorem sweepWords_state (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (rs : List (Inequality m)) (s : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (bok : fitBank rs)
    (l : List (Fin m)) :
    let z:=(sweepWords ps s l rs).1
    z.length=l.length ∧ (∀p∈z,CertifiedTape p.2) ∧
      ∀i,(pickWord i z).1.read=ExactLP.sweep P (ps.map Prod.fst) s l (rs.map entered) i := by
  induction l generalizing rs with
  | nil=>exact ⟨rfl,by simp [sweepWords],fun _=>bitsOf_read _⟩
  | cons i l ih =>
    let u:=unitWord i; let k:=minWord ps rs u.1 s; let z:=sweepWords ps s l (⟨k.1,u.1⟩::rs)
    have U : u.1.ok:=unitWord_ok _; have E : u.1.point=ExactLP.unit i := unitWord_read _
    obtain ⟨K,V⟩:=minWord_read P ps rs u.1 s base ok bok U
    change CertifiedTape k.1 at K
    have B : fitBank (⟨k.1,u.1⟩::rs) := by
      intro p hp; rcases List.mem_cons.mp hp with rfl|e
      · exact ⟨K,U⟩
      exact bok p e
    obtain ⟨Z,O,A⟩:=ih _ B
    refine ⟨congrArg Nat.succ Z,?_,?_⟩
    · intro p hp; rcases List.mem_cons.mp hp with rfl|e
      · exact K
      exact O p e
    intro j
    rw [ExactLP.sweep]; change (pickWord j ((i,k.1)::z.1)).1.read=_
    rw [pickWord]
    by_cases h : j=i
    · subst j
      rw [ite_eq_left ((idxEq_spec ..).1.mpr rfl),Function.update_self]
      simpa only [k,E] using V
    have eq : (idxEq j i).1=false := Bool.eq_false_iff.mpr (fun e=>h (Fin.ext ((idxEq_spec ..).1.mp e)))
    rw [eq,ite_eq_right (by decide),Function.update_of_ne h]
    simpa only [List.map_cons,entered,V,E] using A j

theorem pickWord_ok (i : Fin m) (l : List (Fin m×Fraction)) (H : ∀p∈l,CertifiedTape p.2) :
    CertifiedTape (pickWord i l).1 := by
  induction l with
  | nil=>exact certified_bits _
  | cons p l ih=>rcases p with ⟨j,x⟩; rw [pickWord]; dsimp only; split
                 · exact H _ (List.mem_cons_self ..)
                 exact ih (fun p hp=>H p (List.mem_cons_of_mem _ hp))

def selectWords (ps : List (Fin r×Inequality m)) (s : ℕ) (c : TapeRow m) :=
  let v:=minWord ps [] c s; let a:=sweepWords ps s (List.finRange m) [⟨v.1,c⟩]
  let x:=tabulate (fun i=>pickWord i a.1)
  (x.1,v.2+a.2+x.2+(m+1)*(m+2)+5)

theorem selectWords_read (P : System (Fin r) m) (ps : List (Fin r×Inequality m))
    (c : TapeRow m) (s : ℕ) (base : HoldsRows P ps) (ok : inputOK ps) (co : c.ok) :
    (selectWords ps s c).1.ok ∧ (selectWords ps s c).1.point=ExactLP.select P (ps.map Prod.fst) s c.point := by
  let v:=minWord ps [] c s
  have em : fitBank ([] : List (Inequality m)) := by simp [fitBank]
  obtain ⟨V,vr⟩:=minWord_read P ps [] c s base ok em co
  have one : fitBank [⟨v.1,c⟩] := by simp only [fitBank,List.mem_singleton]; rintro x rfl; exact ⟨V,co⟩
  obtain ⟨_,O,A⟩:=sweepWords_state P ps _ s base ok one (List.finRange m)
  constructor
  · intro j; unfold selectWords; rw [fetch_tabulate]; exact pickWord_ok _ _ O
  funext j; unfold selectWords TapeRow.point; rw [fetch_tabulate]
  simpa only [ExactLP.select,List.map_cons,List.map_nil,entered,vr] using A j

#print axioms sweepWords_state
#print axioms selectWords_read
end KiwiLean.R412.BitWork
