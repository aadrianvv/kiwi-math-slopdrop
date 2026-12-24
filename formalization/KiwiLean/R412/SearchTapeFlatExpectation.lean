import KiwiLean.R412.SearchTapeFlatHistory

/-! True first-exit mean of bit/memory steps, on independent consecutive
flat Boolean rounds. The probability law sees all bits in chronological
order, while costs are computed on the saved state and the actual new
packet and may depend on both. -/
set_option autoImplicit false
set_option maxHeartbeats 200000
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {s:ℕ} {A:Type}
def rawWaiting (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (n:ℕ) (p:Fin n→FlatEvt w):Prop:=
  (wordFinish (flatState w f n (fun j=>List.ofFn (p j)))).1=none
def rawLapWork (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (n:ℕ) (p:Fin n→FlatEvt w) (u:FlatEvt w):ℕ:=
  (lap w f (flatState w f n (fun j=>List.ofFn (p j))) (List.ofFn u)).2.2
def rawLapBill (s W B K H:ℕ):=1+s*popRate B K H+(1+s*(qUnit W+5*(3*W+2)+16))+s*B+4

theorem rawWaiting_read (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (n:ℕ) (p:Fin n→FullEvt w) (W:ℕ) (F:∀i z,Sized W (fieldRun w f i z).1):
    rawWaiting w f n (fun j=>flatRound (fun i=>(w i).1) (p j)) ↔
      Arena.read (fun i t=>eraseCell (fieldRun w f i t).1) (List.finRange s) n p=none:=by
  let st:=wordHistory (fieldRun w f) (List.finRange s) n p
  have K:=wordFinish_spec st (wordHistory_size (fieldRun w f) (List.finRange s) W F n p)
  unfold rawWaiting;rw [flatState_read]
  unfold Arena.read;rw [←wordHistory_erase (fieldRun w f) (List.finRange s) n p,←K.1]
  simp [eraseCell,st]

theorem packetWidthBound (w:Fin s→ℕ×ℕ) (B:ℕ) (H:∀i,(w i).1≤B):
    (List.ofFn fun i=>(w i).1).sum≤s*B:=by
  have h (l:List (Fin s)): (l.map (fun i=>(w i).1)).sum≤l.length*B:=by
    induction l with
    | nil=>simp
    | cons i l ih=>simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.succ_mul]
                   exact (Nat.add_le_add (H i) ih).trans_eq (Nat.add_comm ..)
  simpa only [List.length_finRange,←List.ofFn_eq_map] using h (List.finRange s)

theorem rawLapCost (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (n:ℕ) (p:Fin n→FullEvt w) (u:FullEvt w) (W B K H:ℕ)
    (Z:∀i,(w i).1≤B ∧ (w i).2≤H) (FS:∀i z,Sized W (fieldRun w f i z).1)
    (fee:∀i z,(fieldRun w f i z).2≤K):
    rawLapWork w f n (fun j=>flatRound (fun i=>(w i).1) (p j)) (flatRound (fun i=>(w i).1) u)≤rawLapBill s W B K H:=by
  let st:=wordHistory (fieldRun w f) (List.finRange s) n p;let block:=flatRound (fun i=>(w i).1) u
  have order:st.map Prod.fst=List.finRange s:=tensorHistory_keys ..
  have cnt:st.length=s:=by simpa only [List.length_map,List.length_finRange] using congrArg List.length order
  have pc:=popRound_goodFee w f st (fun i=>List.ofFn (u i)) [] B K H Z (fun i=>List.length_ofFn) (fun i=>fee i (u i))
  rw [order,List.append_nil,cnt] at pc
  have P:(popRound w f st (List.ofFn block)).2≤1+s*popRate B K H:=by rw [flatRound_forward];exact pc
  have S:=tickWord_size (fieldRun w f) u st W (fun i=>FS i _) (wordHistory_size (fieldRun w f) _ W FS n p)
  have C:=(wordFinish_spec (tickWord (fieldRun w f) u st).1 S).2.2
  rw [(tickWord_work (fieldRun w f) u st K (fun i=>fee i _)).2,cnt] at C
  have b:(List.ofFn block).length≤s*B:=(List.length_ofFn (f:=block)).le.trans (packetWidthBound w B (fun i=>(Z i).1))
  unfold rawLapWork;rw [flatState_read];change (lap w f st (List.ofFn block)).2.2≤_
  unfold lap;dsimp only
  rw [show block=flatRound (fun i=>(w i).1) u from rfl,popTensor w f st order u]
  exact Nat.add_le_add_right (Nat.add_le_add (Nat.add_le_add P C) b) 4

theorem flat_first_exit (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (W B K H:ℕ) (Z:∀i,(w i).1≤B ∧ (w i).2≤H) (FS:∀i z,Sized W (fieldRun w f i z).1)
    (fee:∀i z,(fieldRun w f i z).2≤K) (retry:∀i,prob (fun v=>(fieldRun w f i v).1=none)≤7/8):
    ∃ c:ℝ,HasSum (fun n=>Arena.spent (rawWaiting w f n) (rawLapWork w f n)) c ∧
      c≤(rawLapBill s W B K H:ℝ)*(8*s):=by
  classical
  let e:=flatRound (fun i=>(w i).1)
  let ev:=fun i v=>eraseCell (fieldRun w f i v).1
  have r (i):prob (fun u=>ev i u=none)≤7/8:=by simpa [ev,eraseCell] using retry i
  obtain ⟨t,L,T⟩:=Arena.expected_rounds ev (List.finRange s) r
  have tail (n:ℕ):prob (rawWaiting w f n)=Arena.unfinished ev (List.finRange s) n:=by
    let en:(Fin n→FullEvt w)≃(Fin n→FlatEvt w):=Equiv.piCongrRight (fun _=>e)
    rw [←prob_equiv en (rawWaiting w f n)]
    apply congrArg prob;funext p;apply propext
    exact rawWaiting_read w f n p W FS
  have m: HasSum (fun n=>prob (rawWaiting w f n)) t:=by simpa only [tail] using L
  have bound (n) (p:Fin n→FlatEvt w) (_:rawWaiting w f n p) (b:FlatEvt w):
      rawLapWork w f n p b≤rawLapBill s W B K H:=by
    let a:Fin n→FullEvt w:=fun j=>e.symm (p j)
    have nrm:(fun j=>e (a j))=p:=funext fun j=>e.apply_symm_apply _
    exact nrm ▸ e.apply_symm_apply b ▸ rawLapCost w f n a (e.symm b) W B K H Z FS fee
  obtain ⟨c,C,U⟩:=Arena.first_exit_cost (rawWaiting w f) (rawLapWork w f) _ bound m
  refine ⟨c,C,U.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))⟩
  simpa only [Fintype.card_fin] using T

#print axioms rawLapCost
#print axioms flat_first_exit
end KiwiLean.R412.BitWork
