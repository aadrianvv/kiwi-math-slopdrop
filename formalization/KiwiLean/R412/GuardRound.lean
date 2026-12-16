import KiwiLean.R412.GuardMenu
import KiwiLean.R412.GuardReports

/-!
# R412: the complete guarded finite-tape experiment

On every guessed matrix with ordinary static cut names, the
probability of another attempt is at most 7/8. Invalid candidates
can finish early and never have to be retried. The proof on a
truthful guess will rule out that branch on every tape.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 650000
namespace KiwiLean.R412.Perturbation.Exact.Menu
open Adaptive Adaptive.ExactLP Bump Bump.Exact PrivateGrid Shifts.Exact

variable {X I E A L ι : Type*} [Fintype X] [DecidableEq X] [Fintype E] [DecidableEq E]
    [Fintype A] [Fintype ι] [DecidableEq ι] {j M N m l T t k : ℕ} {n : E → ℕ}
    (Z : Menu X I E A) (B : Tables X I L E N m n)
    (P : System ι m) (o : List ι) (b : ℕ) (x : X) (aux : Finset X)

def tryFinal (s : Option (Report X E M m)) (c : Option (Paint X l M))
    (σ : Slots X E l M → Fin k) : Guarded (Accepted X E M m l k) :=
  match s,c with
  | some a,some v => Z.tryGrid B aux a v σ
  | _,_ => some none

def guarded (hm : 0 < M) (u : Supply X E M N m l k T t) :=
  (Z.tryGenerate B P o b x l hm u.1).bind fun s =>
    (tryPaint B hm s u.2.1).bind fun c => Z.tryFinal B aux s c u.2.2

theorem tryFinal_retry [Nonempty E] [Nonempty X] [NeZero k]
    (he : ∀ i, (Z.names i).Legal) (hv : ∀ y, y ∈ B.vertices)
    {hm : 0 < M} {s : Option (Report X E M m)} {v : Blocks X l M t}
    {c : Option (Paint X l M)} (hc : tryPaint B hm s v = some c) :
    prob (fun σ : Slots X E l M → Fin k => Z.tryFinal B aux s c σ = none) ≤ 1/2 := by
  cases s with
  | none => simp [tryFinal,prob,PrivateGrid.mass]
  | some s =>
    cases c with
    | none => simp [tryFinal,prob,PrivateGrid.mass]
    | some c =>
      simp only [tryPaint] at hc
      split at hc
      · next h =>
        obtain ⟨_,hd⟩ := (metricOK_iff _).mp h
        obtain ⟨_,ht,he'⟩ := Option.map_eq_some_iff.mp hc
        obtain rfl := Option.some.inj he'
        obtain ⟨W,rfl⟩ := paint_spec hd hv ht
        exact Z.tryGrid_retry B aux s he hd W
      simp only [Option.some.injEq,reduceCtorEq] at hc

theorem guarded_retry [Nonempty E] [NeZero k]
    (he : ∀ i, (Z.names i).Legal) (hv : ∀ y, y ∈ B.vertices)
    (hm : 0 < 4096*j) (hj : 1 ≤ j) (hn : 2*Fintype.card X ≤ 2^j) (ht : 2*(l+4) ≤ t)
    (hT : RandomClock.attempts (Fintype.card X) (4096*j) N m ≤ T) :
    let bad := fun u : Supply X E (4096*j) N m l k T t => Z.guarded B P o b x aux hm u = none
    prob bad ≤ 7/8 ∧ ∃ c : ℝ, HasSum (rejectPrefix bad) c ∧ c ≤ 8 := by
  let _ : Nonempty X := ⟨x⟩
  intro bad
  suffices hh : prob bad ≤ 7/8 from ⟨hh,expected_eight _ hh⟩
  exact three_tapes (Z.tryGenerate B P o b x l hm)
    (tryPaint B hm) (Z.tryFinal B aux) (Z.tryGenerate_retry B P o b x hm hj hn hT)
    (fun _ s _ => tryPaint_retry B hm hv hj hn ht s)
    (fun _ _ _ _ _ hc => Z.tryFinal_retry B aux he hv hc)
    (Z.guarded B P o b x aux hm) (fun _ _ _ => rfl)

theorem guarded_eq (hm : 0 < M) (hv : ∀ y, y ∈ B.vertices)
    (u : Supply X E M N m l k T t)
    (hg : Z.tryGenerate B P o b x l hm u.1 = (Z.generate B l P o b x hm u.1).map some)
    (hf : ∀ s, Z.generate B l P o b x hm u.1 = some s →
      ∃ D : PseudoMetricSpace X, Scores s.d D ∧ ∀ W : Series D l M,
        Z.tryGrid B aux s W.color u.2.2 = (Z.filterGrid B s W.color u.2.2).map some) :
    Z.guarded B P o b x aux hm u = (Z.run B P o b x hm u).map some := by
  rw [guarded,hg,run]
  cases h : Z.generate B l P o b x hm u.1 with
  | none => rfl
  | some s =>
    obtain ⟨_,hd,he⟩ := hf _ h
    simp only [Option.map_some,Option.bind,tryPaint,hd.metricOK,ite_true]
    cases hc : paint s.d B.vertices hm u.2.1 with
    | none => rfl
    | some c =>
      obtain ⟨W,rfl⟩ := paint_spec hd hv hc
      exact he W

#print axioms guarded_retry
#print axioms guarded_eq
end KiwiLean.R412.Perturbation.Exact.Menu
