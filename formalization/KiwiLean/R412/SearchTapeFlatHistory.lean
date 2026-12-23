import KiwiLean.R412.SearchTapeRoundPackets
import KiwiLean.R412.SearchTapeFlatDraw
import KiwiLean.R412.SearchTapeRestartLaw

/-! Evolve the actual *stored* linear list of candidate records, driven
by one fresh linear bit stream. The former state and the new packet
suffice: the implementation does not recompute previous histories. -/
set_option autoImplicit false
set_option maxHeartbeats 150000
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {s:ℕ} {A:Type}
abbrev FlatEvt (w:Fin s→ℕ×ℕ):=CoinField ((List.ofFn fun i=>(w i).1).sum)
abbrev FullEvt (w:Fin s→ℕ×ℕ):=∀i,CoinField (w i).1
def fieldRun (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ) (i:Fin s) (a:CoinField (w i).1):=
  f i (List.ofFn a)

def lap (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ) (s':WireState (Fin s) A) (bits:Word):=
  let p:=popRound w f s' bits;let r:=wordFinish p.1.1;(p.1.1,r.1,p.2+r.2+bits.length+4)
def flatState (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ): (n:ℕ)→(Fin n→Word)→WireState (Fin s) A
  | 0,_=>(List.finRange s).map (fun i=>(i,none))
  | n+1,p=>(popRound w f (flatState w f n (fun j=>p j.castSucc)) (p (Fin.last n))).1.1

theorem tickSpecialize (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ) (u:FullEvt w) (t:WireState (Fin s) A):
    tickWord f (fun i=>List.ofFn (u i)) t=tickWord (fieldRun w f) u t:=by
  induction t with
  | nil=>rfl
  | cons p r ih=>rcases p with ⟨i,p⟩;cases p <;>simp only [tickWord,ih,fieldRun]

theorem tensorHistory_keys (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (n:ℕ) (p:Fin n→FullEvt w):
    (wordHistory (fieldRun w f) (List.finRange s) n p).map Prod.fst=List.finRange s:=by
  induction n with
  | zero=>simp [wordHistory,List.map_map,Function.comp_def]
  | succ n ih=>
    rw [wordHistory,←tickSpecialize w f,tickOrder,ih]

theorem popTensor (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (t:WireState (Fin s) A) (H:t.map Prod.fst=List.finRange s) (u:FullEvt w):
    (popRound w f t (List.ofFn (flatRound (fun i=>(w i).1) u))).1=((tickWord (fieldRun w f) u t).1,[]):=by
  have P:=popRound_read w f (fun i=>List.ofFn (u i)) (fun i=>List.length_ofFn) t []
  rw [H,List.append_nil,tickSpecialize] at P
  rw [flatRound_forward];exact P

theorem flatState_read (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (n:ℕ) (p:Fin n→FullEvt w):
    flatState w f n (fun j=>List.ofFn (flatRound (fun i=>(w i).1) (p j)))=
      wordHistory (fieldRun w f) (List.finRange s) n p:=by
  induction n with
  | zero=>rfl
  | succ n ih=>rw [flatState,ih (fun j=>p j.castSucc),popTensor _ _ _ (tensorHistory_keys ..)];rfl

theorem flatLap_spec (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (n:ℕ) (p:Fin n→FullEvt w) (u:FullEvt w) (W:ℕ) (fs:∀i t,Sized W (fieldRun w f i t).1):
    let st:=flatState w f n (fun j=>List.ofFn (flatRound (fun i=>(w i).1) (p j)))
    eraseCell (lap w f st (List.ofFn (flatRound (fun i=>(w i).1) u))).2.1=
      Arena.finish (Arena.tick (fun i t=>eraseCell (fieldRun w f i t).1)
        (Arena.history (fun i t=>eraseCell (fieldRun w f i t).1) (List.finRange s) n p) u):=by
  intro st
  let t:=wordHistory (fieldRun w f) (List.finRange s) n p
  have eq:st=t:=flatState_read ..;rw [eq]
  unfold lap;dsimp only
  rw [popTensor _ _ t (tensorHistory_keys ..) u]
  have F:=wordFinish_spec (tickWord (fieldRun w f) u t).1 (tickWord_size (fieldRun w f) u t W
    (fun i=>fs i _) (wordHistory_size (fieldRun w f) (List.finRange s) W fs n p))
  rw [F.1,tickWord_value,wordHistory_erase]

#print axioms flatState_read
#print axioms flatLap_spec
end KiwiLean.R412.BitWork
