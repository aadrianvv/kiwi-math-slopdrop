import KiwiLean.R412.SearchTapeGraphHistory

/-! First-exit law of the *stored* physical program, with the four fixed
state-cell operations of the actual machine step itself counted. It is
not the expected running time of a recursed finite-time simulator. -/
set_option autoImplicit false
set_option synthInstance.maxSize 6144
set_option maxHeartbeats 200000
noncomputable section
namespace KiwiLean.R412.Routing.Diagram.Search.StaticMeter
open BitWork ForestMeter PrivateGrid
variable {h n:ℕ} {V E:Type} [Fintype V] [Fintype E] {H:Diagram V E}
    (bits:Word) (pages:List (ActualPage H h n))
set_option quotPrecheck false
local notation "w" => deckWidth pages
local notation "f" => deckRun pages (physicalSubmit bits)
theorem machine_exit_cost (W B K J:ℕ) (Z:∀i,(w i).1≤B ∧ (w i).2≤J)
    (SZ:∀i v,Sized W (fieldRun w f i v).1) (fee:∀i v,(fieldRun w f i v).2≤K)
    (retry:∀i,prob (fun v=>(fieldRun w f i v).1=none)≤7/8):
    (∃r:ℝ,HasSum (fun t=>prob (machineWaiting bits pages t)) r ∧ r≤8*pages.length) ∧
    Filter.Tendsto (fun t=>prob (machineWaiting bits pages t)) Filter.atTop (nhds 0) ∧
    ∃c:ℝ,HasSum (fun t=>Arena.spent (machineWaiting bits pages t) (machineVisit bits pages t)) c ∧
      c≤((rawLapBill pages.length W B K J:ℝ)+4)*(8*pages.length):=by
  classical
  let e:=flatRound (fun i=>(w i).1)
  let ev:=fun i v=>eraseCell (fieldRun w f i v).1
  let ids:=List.finRange pages.length
  have r (i):prob (fun u=>ev i u=none)≤7/8:=by simpa only [ev,eraseCell,Option.map_eq_none_iff] using retry i
  obtain ⟨t,L,T⟩:=Arena.expected_rounds ev ids r
  have tail (k:ℕ):prob (machineWaiting bits pages k)=Arena.unfinished ev ids k:=by
    let en:(Fin k→FullEvt w)≃(Fin k→FlatEvt w):=Equiv.piCongrRight (fun _=>e)
    rw [←prob_equiv en (machineWaiting bits pages k)]
    apply congrArg prob;funext p;apply propext
    exact (waiting_eq bits pages k _).trans (rawWaiting_read w f k p W SZ)
  have m:HasSum (fun k=>prob (machineWaiting bits pages k)) t:=by simpa only [tail] using L
  have bound (k) (p:Fin k→FlatEvt w) (_:machineWaiting bits pages k p) (b:FlatEvt w):
      machineVisit bits pages k p b≤rawLapBill pages.length W B K J+4:=by
    let a:Fin k→FullEvt w:=fun j=>e.symm (p j)
    have U:(fun j=>e (a j))=p:=funext fun j=>e.apply_symm_apply _
    rw [work_eq]
    exact Nat.add_le_add_right (U ▸ e.apply_symm_apply b ▸ rawLapCost w f k a (e.symm b) W B K J Z SZ fee) 4
  have RT:t≤8*pages.length:=by simpa only [Fintype.card_fin] using T
  obtain ⟨c,C,U⟩:=Arena.first_exit_cost (machineWaiting bits pages) (machineVisit bits pages) _ bound m
  refine ⟨⟨t,m,RT⟩,m.summable.tendsto_atTop_zero,⟨c,C,?_⟩⟩
  exact_mod_cast U.trans (mul_le_mul_of_nonneg_left RT (by positivity))
#print axioms machine_exit_cost
end KiwiLean.R412.Routing.Diagram.Search.StaticMeter
