import KiwiLean.R412.SearchFractionCompareCost
import KiwiLean.R412.GuessState

/-! Streaming restart for the whole candidate stock. Finished rows are
retained on bounded tapes, not rerun by replaying the entire history.
Comparisons between their final measured prices are real rational bit
operations. The fair supply and the per-row work are charged separately. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {I A : Type*} {B : I→Type*}
abbrev WireOffer (A : Type*) := A×Fraction
abbrev WireState (I A : Type*) := List (I×Guarded (WireOffer A))

def eraseOffer (p : WireOffer A) : Arena.Offer A := (p.1,p.2.read)
def eraseCell (p : Guarded (WireOffer A)) : Guarded (Arena.Offer A) := p.map (fun v=>v.map eraseOffer)
def eraseState (s : WireState I A) := s.map (fun p=>(p.1,eraseCell p.2))
def Sized (w : ℕ) (p : Guarded (WireOffer A)) := ∀a,p=some (some a) → a.2.valid ∧ a.2.width≤w

def smallerWord : Option (WireOffer A)→Option (WireOffer A)→Option (WireOffer A)×ℕ
  | none,v => (v,2)
  | some a,none => (some a,2)
  | some a,some b => let v:=leQ a.2 b.2; (some (if v.1 then a else b),v.2+3)

def mergeWord : Guarded (WireOffer A)→Guarded (WireOffer A)→Guarded (WireOffer A)×ℕ
  | some a,some b => let q:=smallerWord a b; (some q.1,q.2+3)
  | _,_ => (none,2)

theorem wordMerge_spec {w} (p q : Guarded (WireOffer A)) (P : Sized w p) (Q : Sized w q) :
    eraseCell (mergeWord p q).1=Arena.merge (eraseCell p) (eraseCell q) ∧
    Sized w (mergeWord p q).1 ∧ (mergeWord p q).2≤qUnit w+5*(3*w+2)+13 := by
  have both (a b:WireOffer A) (P:Sized w (some (some a))) (Q:Sized w (some (some b))) :
      eraseCell (mergeWord (some (some a)) (some (some b))).1=Arena.merge (eraseCell (some (some a))) (eraseCell (some (some b))) ∧
      Sized w (mergeWord (some (some a)) (some (some b))).1 ∧
      (mergeWord (some (some a)) (some (some b))).2≤qUnit w+5*(3*w+2)+13 := by
    have H := leQ_read (P a rfl).1 (Q b rfl).1
    have C := leQ_work a.2 b.2 (P a rfl).2 (Q b rfl).2
    by_cases h : a.2.read≤b.2.read
    · have c:=H.mpr h
      simp [mergeWord,smallerWord,c,Arena.merge,Arena.cheaper,eraseCell,eraseOffer,h,Sized] at P Q ⊢
      exact ⟨P,by omega⟩
    have c : ¬(leQ a.2 b.2).1=true := fun t=>h (H.mp t)
    simp [mergeWord,smallerWord,c,Arena.merge,Arena.cheaper,eraseCell,eraseOffer,h,Sized] at P Q ⊢
    exact ⟨Q,by omega⟩
  rcases p with _|(_|a) <;> rcases q with _|(_|b)
  all_goals first | exact both _ _ P Q | simp_all [mergeWord,smallerWord,eraseCell,Arena.merge,Arena.cheaper,Sized] <;> omega

def wordFinish : WireState I A→Guarded (WireOffer A)×ℕ
  | [] => (some none,1)
  | p::l => let r:=wordFinish l; let z:=mergeWord p.2 r.1; (z.1,r.2+z.2+3)

theorem wordFinish_spec {w} (s : WireState I A) (h : ∀p∈s,Sized w p.2) :
    eraseCell (wordFinish s).1=Arena.finish (eraseState s) ∧ Sized w (wordFinish s).1 ∧
    (wordFinish s).2≤1+s.length*(qUnit w+5*(3*w+2)+16) := by
  induction s with
  | nil => simp [eraseCell,wordFinish,Arena.finish,eraseState,Sized]
  | cons p l ih =>
    obtain ⟨r,z,t⟩:=ih (fun u hu=>h u (List.mem_cons_of_mem _ hu))
    have M:=wordMerge_spec p.2 (wordFinish l).1 (h p (by simp)) z
    constructor
    · change eraseCell (mergeWord _ _).1=Arena.merge (eraseCell p.2) (Arena.finish (eraseState l)); rw [M.1,r]
    refine ⟨M.2.1,?_⟩
    change (wordFinish l).2+(mergeWord p.2 (wordFinish l).1).2+3≤1+(l.length+1)*_
    rw [Nat.succ_mul]; have _H:=M.2.2; omega

def tickWord (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (u : ∀i,B i) : WireState I A→WireState I A×ℕ
  | [] => ([],1)
  | (i,p)::l => let t:=tickWord f u l
                  match p with
                  | some a => ((i,some a)::t.1,t.2+3)
                  | none => let a:=f i (u i); ((i,a.1)::t.1,a.2+t.2+4)

theorem tickWord_value (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (u : ∀i,B i) (s : WireState I A) :
    eraseState (tickWord f u s).1=Arena.tick (fun i z=>eraseCell (f i z).1) (eraseState s) u := by
  induction s with
  | nil => rfl
  | cons p l ih =>
    rcases p with ⟨i,p⟩
    cases p <;> simp [tickWord,eraseState,Arena.tick,Arena.advance,eraseCell] at ih ⊢ <;> exact ih

theorem tickWord_work (f : ∀i,B i→Guarded (WireOffer A)×ℕ) (u : ∀i,B i) (s : WireState I A)
    (K : ℕ) (c : ∀i,(f i (u i)).2≤K) :
    (tickWord f u s).2≤1+s.length*(K+4) ∧ (tickWord f u s).1.length=s.length := by
  induction s with
  | nil => simp [tickWord]
  | cons p l ih =>
    rcases p with ⟨i,p⟩
    have bound:=ih.1
    have head:=c i
    cases p with
    | none =>
      refine ⟨?_,congrArg (·+1) ih.2⟩
      change (f i (u i)).2+(tickWord f u l).2+4≤1+(l.length+1)*(K+4)
      rw [Nat.succ_mul];omega
    | some a =>
      refine ⟨?_,congrArg (·+1) ih.2⟩
      change (tickWord f u l).2+3≤1+(l.length+1)*(K+4)
      rw [Nat.succ_mul];omega

#print axioms wordFinish_spec
#print axioms tickWord_value
#print axioms tickWord_work
end KiwiLean.R412.BitWork
