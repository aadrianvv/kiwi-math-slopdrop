import KiwiLean.R412.TerminalBits

/-!
# R412: arithmetic of any returned terminal table

No witness or geometric promise is needed for this estimate. A
returned payload was in fact drawn at the final LP point. Project
to the guarded kernel to obtain its precision and charge.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 2048
set_option maxHeartbeats 600000
namespace KiwiLean.R412
open PrivateGrid Adaptive Adaptive.ExactLP

namespace Adaptive.ExactLP.TrialKernel
variable {Ω T : Type*} {m : ℕ} (K : TrialKernel Ω T m)

def Drawn (s : Progress T m) :=
  ∀ t, s.found = some t → ∃ u, K.draw s.x u = some t

theorem drawn_step (s : Progress T m) (hs : K.Drawn s)
    (j : ℕ) (u : Ω) (r : Progress T m) (hr : K.step s j u = some r) : K.Drawn r := by
  rw [step] at hr
  cases hx : s.found with
  | some t =>
    rw [hx] at hr
    exact Option.some.inj hr ▸ hs
  | none =>
    rw [hx] at hr
    obtain ⟨t,ht,he⟩ := Option.bind_eq_some_iff.mp hr
    rw [advance] at he
    cases hi : K.inspect s.x t with
    | none =>
      rw [hi] at he
      obtain rfl := Option.some.inj he
      intro a ha
      obtain rfl := Option.some.inj ha
      exact ⟨u,ht⟩
    | some a =>
      rw [hi] at he
      obtain ⟨v,hv,rfl⟩ := Option.map_eq_some_iff.mp he
      intro a ha
      contradiction

theorem drawn {w : Fin (outer m K.A) → Ω} {r : Progress T m} (hr : K.run w = some r) :
    K.Drawn r :=
  evolve_spec (R := fun s _ => K.Drawn s) (N := outer m K.A)
    (fun _ h => by contradiction) (fun s j _ hs => K.drawn_step s hs j) le_rfl hr

end Adaptive.ExactLP.TrialKernel

namespace Bump.Exact.Tables
open Clock.ExactClock RandomClock

variable {X I L E ι : Type*} [Fintype X] [DecidableEq X] [Fintype ι] [DecidableEq ι]
    {m M N t b a p r k : ℕ} {n : E → ℕ} {P : System ι m} {o : List ι}
    {T : Tables X I L E N m n} {x : X} {hm : 0 < M}
    {s : Progress (Stage X M) m} {u : Tape X M N m t} {D : ℚ} {raw : E → X → ℚ}

theorem StaticBits.output (H : T.StaticBits a r k) (ho : ∀ i, i ∈ o) (hb : P.box)
    (hs : P.bits b) (hd : 0 < m) (hD : Short p D) (ht : ∀ e x, Short p (raw e x))
    (hr : solveFull P o b T.coor T.vertices (T.kit M) x hm t u = some s)
    {z : Stage X M} (hz : s.found = some z) :
    let V := Fintype.card X
    let B := solutionBits m (Fintype.card ι) b (cutBound N V) + 1
    let A := terminalBits V M N m p a B T.labels.labels.card r k
    P.feasible s.x ∧ s.charge ≤ lpInspections m (Fintype.card ι) o.length b (cutBound N V) ∧
      ∀ i j, Short A (T.terminal D raw s.x z i j) := by
  simp only [solveFull] at hr
  split at hr
  · next hg =>
    obtain ⟨r,hu,rfl⟩ := Option.map_eq_some_iff.mp hr
    let K := kernel P o b T.coor T.vertices (T.kit M) x hm t
    let F := fullKernel P o b T.coor T.vertices (T.kit M) x hm t
    have he : K.run u = some (r.project Stage.tower) := by
      have hh : (F.run u).map (Progress.project Stage.tower) = K.run u :=
        K.project_run Stage.tower (fun y w => (T.kit M y).full x hm w) (fun _ _ => rfl) u
      rw [← hh]
      exact congrArg (Option.map (Progress.project Stage.tower)) hu
    obtain ⟨hf,hy,hc,_⟩ := prefix_budget (Q := T.kit M) (d := T.coor) (x := x)
      (hm := hm) ho hb hs hd H.cover hg le_rfl he
    obtain ⟨w,hw⟩ := F.drawn hu z hz
    exact ⟨hf,hc,H.terminal_short hD ht hy (p := w) (x := x) (hm := hm) hw⟩
  contradiction

#print axioms TrialKernel.drawn
#print axioms StaticBits.output
end Bump.Exact.Tables
end KiwiLean.R412
