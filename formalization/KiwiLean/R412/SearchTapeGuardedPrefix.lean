import KiwiLean.R412.GuardLevel
import KiwiLean.R412.ClockMemoryBits

/-! On every accepted guarded prefix, including prefixes of erroneous
guesses, the ordinary clock has followed exactly the same tape. Hence
the common grid bounds the width of every stored old/new distance
uniformly in the number of completed levels; a recurrence that repeatedly
raises the previous bit width to a power is neither assumed nor needed. -/
set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 130000
namespace KiwiLean.R412.PrivateGrid.Guarded
variable {α σ:Type*}
theorem surviving_fold (f:σ→ℕ→α→Guarded σ) (g:σ→ℕ→α→Option σ)
    (F:∀s n a v,f s n a=some (some v) → g s n a=some v)
    (s:σ) (n:ℕ) (u:Fin n→α) (v:σ) (H:fold f s n u=some (some v)) :
    evolve g s n u=some v := by
  induction n generalizing v with
  | zero=>exact congrArg (·.join) H
  | succ n ih=>
    change (fold f s n (fun i=>u i.succ)).bind (fun p=>next f p n (u 0))=some (some v) at H
    rcases Option.bind_eq_some_iff.mp H with ⟨p,hp,e⟩
    cases p with
    | none=>simp [next] at e
    | some a=>
      have t:=ih (fun i=>u i.succ) a hp
      change (evolve g s n (fun i=>u i.succ)).bind (fun a=>g a n (u 0))=some v
      rw [t];exact F a n (u 0) v e
end KiwiLean.R412.PrivateGrid.Guarded

namespace KiwiLean.R412.Bump.Exact.Kit
open PrivateGrid Adaptive
variable {X I:Type} [Fintype X] [DecidableEq X] {M N m b t:ℕ}
theorem step_of_guarded (Q:Kit X I M N m) (hm:0<M) (a:Stage X M) (j:ℕ)
    (d:Deal X M t) (v:Stage X M) (H:Q.guarded hm a j d=some (some v)) : Q.step hm a j d=some v := by
  by_cases ok:Q.allow a j=true
  · rw [guarded,ite_eq_left ok] at H
    rcases Option.bind_eq_some_iff.mp H with ⟨c,hc,e⟩
    by_cases valid:Shifts.Exact.metricOK (Q.table a j c)=true
    · rw [conclude,ite_eq_left valid] at e
      rcases Option.map_eq_some_iff.mp e with ⟨s,h,hs⟩
      cases Option.some.inj hs
      rw [step,hc];exact h
    simp [conclude,valid] at e
  simp [guarded,ok] at H

theorem InputBits.guarded_words {Q:Kit X I M N m} (B:Q.InputBits b) (hm:0<M) (x:X)
    (j:ℕ) (dj:j≤N+1) (u:Fin j→Deal X M t) (a:Stage X M)
    (H:Guarded.fold (Q.guarded hm) (Stage.start x hm) j u=some (some a)) :
    (∀p q,Short (metricBits (Fintype.card X) M N m Q.labels.labels.card b) (a.previous p q)) ∧
    (j≤N→∀c p q,Short (metricBits (Fintype.card X) M N m Q.labels.labels.card b) (Q.table a j c p q)) := by
  have E:=Guarded.surviving_fold _ _ (step_of_guarded Q hm) _ _ _ _ H
  exact ⟨B.prefix_short dj E,fun h=>B.table_short h E⟩

#print axioms InputBits.guarded_words
end KiwiLean.R412.Bump.Exact.Kit
