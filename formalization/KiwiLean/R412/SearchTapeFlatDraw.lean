import KiwiLean.R412.SearchTapeCoinBank
import KiwiLean.R412.SearchTapeRestart

/-! No product-of-oracles input to a search round. Read one consecutive
Boolean tape in physical row order. Completed attempts still consume their
own prescribed share, but are never run or laid out again. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {I A:Type}

def popRound (width:I→ℕ×ℕ) (f:I→Word→Guarded (WireOffer A)×ℕ) :
    WireState I A→Word→(WireState I A×Word)×ℕ
  | [],u=>(([],u),1)
  | (i,opt)::r,u=>
    let w:=width i;let g:=popField w.1 u;let t:=popRound width f r g.1.2
    match opt with
    | some a=>(((i,some a)::t.1.1,t.1.2),w.2+g.2+t.2+5)
    | none=>let v:=f i g.1.1;(((i,v.1)::t.1.1,t.1.2),w.2+g.2+v.2+t.2+6)

theorem popRound_read (width:I→ℕ×ℕ) (f:I→Word→Guarded (WireOffer A)×ℕ)
    (u:I→Word) (V:∀i,(u i).length=(width i).1) (s:WireState I A) (tail:Word):
    (popRound width f s ((s.map Prod.fst).flatMap u++tail)).1=((tickWord f u s).1,tail):=by
  induction s with
  | nil=>rfl
  | cons p r ih=>
    rcases p with ⟨i,opt⟩
    have H:=popField_prefix (u i) ((r.map Prod.fst).flatMap u++tail)
    rw [V i] at H
    cases opt <;>simp only [List.map_cons,List.flatMap_cons,List.append_assoc,popRound,H,ih,tickWord]

theorem tickOrder (f:I→Word→Guarded (WireOffer A)×ℕ) (u:I→Word) (s:WireState I A):
    (tickWord f u s).1.map Prod.fst=s.map Prod.fst:=by
  induction s with
  | nil=>rfl
  | cons p r ih=>rcases p with ⟨i,opt⟩;cases opt <;>simp only [tickWord,List.map_cons,ih]

def popRate (w k h:ℕ):=h+(2+3*w)+k+6
theorem popRound_fee (width:I→ℕ×ℕ) (f:I→Word→Guarded (WireOffer A)×ℕ)
    (s:WireState I A) (u:Word) (w k h:ℕ)
    (W:∀i,(width i).1≤w ∧ (width i).2≤h) (F:∀i a,(f i a).2≤k) :
    (popRound width f s u).2≤1+s.length*popRate w k h:=by
  induction s generalizing u with
  | nil=>simp [popRound]
  | cons head r ih=>
    rcases head with ⟨i,opt⟩
    let a:=popField (width i).1 u;let t:=popRound width f r a.1.2
    have H:a.2≤2+3*w:=(popField_work (width i).1 u).trans (Nat.add_le_add_left (Nat.mul_le_mul_left 3 (W i).1) 2)
    have D:t.2≤1+r.length*popRate w k h:=ih a.1.2
    have HH:=(W i).2;have ff:=F i a.1.1
    cases opt with
    | none=>change _+a.2+(f i a.1.1).2+t.2+6≤1+(r.length+1)*popRate w k h
            rw [Nat.succ_mul];unfold popRate at *;omega
    | some a'=>change _+a.2+t.2+5≤1+(r.length+1)*popRate w k h
               rw [Nat.succ_mul];unfold popRate at *;omega

/-- Each row's evaluator may have a bound only on correctly sized words:
the physically requested share of a properly sized full round suffices. -/
theorem popRound_goodFee (width:I→ℕ×ℕ) (f:I→Word→Guarded (WireOffer A)×ℕ)
    (s:WireState I A) (u:I→Word) (tail:Word) (w k h:ℕ)
    (W:∀i,(width i).1≤w ∧ (width i).2≤h) (V:∀i,(u i).length=(width i).1) (F:∀i,(f i (u i)).2≤k):
    (popRound width f s ((s.map Prod.fst).flatMap u++tail)).2≤1+s.length*popRate w k h:=by
  induction s with
  | nil=>simp [popRound]
  | cons head r ih=>
    rcases head with ⟨i,opt⟩
    let rest:=(r.map Prod.fst).flatMap u++tail
    let a:=popField (width i).1 ((u i)++rest)
    have H:a.1=(u i,rest):=by
      change (popField (width i).1 _).1=_;rw [←V i];exact popField_prefix .. 
    have Hc:a.2≤2+3*w:=(popField_work _ _).trans (Nat.add_le_add_left (Nat.mul_le_mul_left _ (W i).1) 2)
    have hh:=(W i).2;have ff:=F i
    change (popRound width f r rest).2≤1+r.length*popRate w k h at ih
    cases opt with
    | none=>
      simp only [List.map_cons,List.flatMap_cons,List.append_assoc,popRound,List.length_cons,Nat.succ_mul]
      change (width i).2+a.2+(f i a.1.1).2+(popRound width f r a.1.2).2+6≤_
      rw [H];dsimp only;unfold popRate at *;omega
    | some q=>
      simp only [List.map_cons,List.flatMap_cons,List.append_assoc,popRound,List.length_cons,Nat.succ_mul]
      change (width i).2+a.2+(popRound width f r a.1.2).2+5≤_
      rw [H];dsimp only;unfold popRate at *;omega

#print axioms popRound_read
#print axioms popRound_goodFee
end KiwiLean.R412.BitWork
