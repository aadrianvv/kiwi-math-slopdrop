import KiwiLean.R412.SearchTapeFlatExpectation
import KiwiLean.R412.GuessResult

/-! Quality of the actual retained stream of serialized answers.  A true
physical row and sound individual archived offers suffice even when
signatures differ by candidate and bad rows occur before or after it.
No auxiliary decoded candidate list or product-coin oracle is run. -/
set_option autoImplicit false
set_option maxHeartbeats 160000
namespace KiwiLean.R412.BitWork
open PrivateGrid
variable {s:ℕ} {A:Type}
def flatAnswer (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ) (t:ℕ)
    (u:Fin t→FlatEvt w):Guarded (WireOffer A):=
  (wordFinish (flatState w f t (fun i=>List.ofFn (u i)))).1

theorem flatAnswer_tensor (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (t:ℕ) (u:Fin t→FullEvt w) (W:ℕ) (size:∀i z,Sized W (fieldRun w f i z).1):
    eraseCell (flatAnswer w f t (fun j=>flatRound (fun i=>(w i).1) (u j)))=
      Arena.read (fun i v=>eraseCell (fieldRun w f i v).1) (List.finRange s) t u:=by
  let st:=wordHistory (fieldRun w f) (List.finRange s) t u
  have E:=(wordFinish_spec st (wordHistory_size (fieldRun w f) (List.finRange s) W size t u)).1
  unfold flatAnswer;rw [flatState_read]
  exact E.trans (congrArg Arena.finish (wordHistory_erase (fieldRun w f) (List.finRange s) t u))

theorem flatAnswer_quality (w:Fin s→ℕ×ℕ) (f:Fin s→Word→Guarded (WireOffer A)×ℕ)
    (W:ℕ) (size:∀i z,Sized W (fieldRun w f i z).1) (predicate:A→ℚ→Prop)
    (sound:∀i z p,(fieldRun w f i z).1=some (some p)→predicate p.1 p.2.read)
    (K:ℝ) (good:∃i,∀z,(fieldRun w f i z).1≠none→
      ∃p,(fieldRun w f i z).1=some (some p) ∧ (p.2.read:ℝ)≤K)
    (t:ℕ) (u:Fin t→FlatEvt w) (stop:flatAnswer w f t u≠none):
    ∃p,flatAnswer w f t u=some (some p) ∧ predicate p.1 p.2.read ∧ (p.2.read:ℝ)≤K:=by
  let e:=flatRound (fun i=>(w i).1)
  let a:Fin t→FullEvt w:=fun j=>e.symm (u j)
  let run:=fun i v=>eraseCell (fieldRun w f i v).1
  have U:(fun j=>e (a j))=u:=funext fun j=>e.apply_symm_apply _
  have E:eraseCell (flatAnswer w f t u)=Arena.read run (List.finRange s) t a:=by
    rw [←U]
    exact flatAnswer_tensor w f t a W size
  have done:Arena.read run (List.finRange s) t a≠none:=by
    rw [←E]
    intro hn
    exact stop (Option.map_eq_none_iff.mp hn)
  obtain ⟨i,hi⟩:=good
  have win (v) (live:run i v≠none):∃p,run i v=some (some p) ∧ (p.2:ℝ)≤K:=by
    obtain ⟨p,hp,price⟩:=hi v (by
      intro hn;apply live;simp only [run,eraseCell,hn,Option.map_none])
    exact ⟨eraseOffer p,by simp only [run,hp,eraseCell,Option.map_some],price⟩
  have valid (j:Fin s) (_:j∈List.finRange s) (z) (p) (yes:run j z=some (some p)):predicate p.1 p.2:=by
    obtain ⟨v,hv,hr⟩:=Option.map_eq_some_iff.mp yes
    obtain ⟨q,hq,out⟩:=Option.map_eq_some_iff.mp hr
    exact out ▸ sound j z q (hv.trans (congrArg some hq))
  obtain ⟨p,hit,ver,price⟩:=Arena.complete run (List.mem_finRange i) win valid done
  obtain ⟨v,hv,hr⟩:=Option.map_eq_some_iff.mp (E.trans hit)
  obtain ⟨q,hq,ep⟩:=Option.map_eq_some_iff.mp hr
  refine ⟨q,hv.trans (congrArg some hq),?_,?_⟩
  · rw [←ep] at ver
    exact ver
  rw [←ep] at price
  exact price
#print axioms flatAnswer_tensor
#print axioms flatAnswer_quality
end KiwiLean.R412.BitWork
