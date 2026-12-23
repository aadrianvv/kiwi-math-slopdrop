import KiwiLean.R412.SearchTapeGraphMachine
import KiwiLean.R412.SearchTapeFlatPrize

/-! Exact step-by-step semantics of the executable machine with fixed
immutable pages and retained state. History is used only to describe
the law, not inside the transition or its cost. -/
set_option autoImplicit false
set_option synthInstance.maxSize 8192
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
def warmStart (bits:Word) (pages:List (ActualPage H h n)):TapeMachine H h n:=
  ⟨bits,pages,(initialRefs pages).1⟩
def TapeMachine.replay (g:TapeMachine H h n):(t:ℕ)→(Fin t→Word)→TapeMachine H h n
  | 0,_=>g
  | t+1,b=>let last:=g.replay t (fun j=>b j.castSucc);(last.step (b (Fin.last t))).1

variable (bits:Word) (pages:List (ActualPage H h n))
set_option quotPrecheck false
local notation "w" => deckWidth pages
local notation "f" => deckRun pages (physicalSubmit bits)
theorem warm_replay (t:ℕ) (u:Fin t→Word):
    (warmStart bits pages).replay t u=⟨bits,pages,flatState w f t u⟩:=by
  induction t with
  | zero=>exact congrArg (fun v=>(⟨bits,pages,v⟩:TapeMachine H h n)) (initialRefs_spec pages).1
  | succ t ih=>rw [TapeMachine.replay,ih];rfl
def machineWaiting (t:ℕ) (u:Fin t→FlatEvt w):Prop:=
  (wordFinish ((warmStart bits pages).replay t (fun i=>List.ofFn (u i))).state).1=none
def machineVisit (t:ℕ) (u:Fin t→FlatEvt w) (b:FlatEvt w):ℕ:=
  (((warmStart bits pages).replay t (fun i=>List.ofFn (u i))).step (List.ofFn b)).2.2
theorem waiting_eq (t:ℕ) (u:Fin t→FlatEvt w):
    machineWaiting bits pages t u↔rawWaiting w f t u:=by unfold machineWaiting;rw [warm_replay];rfl
theorem work_eq (t:ℕ) (u:Fin t→FlatEvt w) (b:FlatEvt w):
    machineVisit bits pages t u b=rawLapWork w f t u b+4:=by unfold machineVisit;rw [warm_replay];rfl
def machineAnswer (t:ℕ) (u:Fin t→FlatEvt w):Guarded (DiskFrame×Fraction):=
  (wordFinish ((warmStart bits pages).replay t (fun i=>List.ofFn (u i))).state).1
theorem machineAnswer_flat (t:ℕ) (u:Fin t→FlatEvt w):machineAnswer bits pages t u=flatAnswer w f t u:=by
  unfold machineAnswer;rw [warm_replay];rfl
#print axioms warm_replay
#print axioms work_eq
#print axioms machineAnswer_flat
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
