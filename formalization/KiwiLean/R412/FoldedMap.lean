import KiwiLean.R412.PassageTime

/-!
# R412: the global continuous fold and interpolation

At an identified point, every incident passage agrees with the
image of the shared vertex. Thus the raw arc evaluations glue
without requiring a measurable or continuous choice of coordinates.
The intrinsic distance bound proves the global Lipschitz estimate.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y Z : Type*} [MetricSpace Y] [MetricSpace Z]

namespace Diagram

structure Bent (H : Diagram V E) (O : Host Y E) (S : Finset E) (h : ℕ)
    (T : Host Z E) (p : V → Z) where
  clock : ∀ e, H.Passage O.length S h T p e
  send : Y → Z
  agree : ∀ e, ∀ s ∈ Set.Icc 0 (O.length e), send (O.atPos e s) = (clock e).evaluation s
  lip : LipschitzWith 1 send
  onto : Function.Surjective send

variable {H : Diagram V E} {O : Host Y E} {q : V → Y} {S : Finset E} {h : ℕ}
  {T : Host Z E} {p : V → Z} {G : SimpleGraph X}

theorem Fold.bend (B : H.Fold O.length S h T p) (A : H.Intrinsic O q) :
    Nonempty (H.Bent O S h T p) := by
  let J := fun e => Classical.choice (B.arc e)
  choose e u hu hh using O.cover
  let f (y : Y) := (J (e y)).evaluation (u y)
  have he (a : E) (s : ℝ) (hs : s ∈ Set.Icc 0 (O.length a)) :
      f (O.atPos a s) = (J a).evaluation s := by
    suffices ∀ y, y = O.atPos a s → f y = (J a).evaluation s from this _ rfl
    intro y hy
    unfold f
    rcases A.aligned _ _ (hu y) a s hs ((hh y).symm.trans hy) with ⟨h₁,h₂⟩|⟨v,h₁,h₂⟩
    · rw [h₁,h₂]
    rw [(J _).tip A h₁,(J _).tip A h₂]
  refine ⟨⟨J,f,he,A.lip f ?_,?_⟩⟩
  · intro a s hs t ht
    rw [he a _ hs,he a _ ht]
    exact (J a).lip A hs ht
  intro z
  obtain ⟨a,t,ht,rfl⟩ := T.cover z
  obtain ⟨s,hs,hq⟩ := (J a).reaches A ht
  exact ⟨O.atPos a s,(he _ _ hs).trans hq⟩

namespace Bent

variable (B : H.Bent O S h T p) (F : Interpolation G Y)

def push : Interpolation G Z where
  send x := B.send (F.send x)
  curve a c t := B.send (F.curve a c t)
  speed a c := by simpa only [one_mul,Function.comp_def] using B.lip.comp (F.speed a c)
  start a c := congrArg _ (F.start a c)
  finish a c h₁ := congrArg _ (F.finish a c h₁)
  covers z := by
    obtain ⟨y,rfl⟩ := B.onto z
    obtain ⟨x,u,t,ht,rfl⟩ := F.covers y
    exact ⟨x,u,t,ht,rfl⟩

theorem at_pos {x : X} {e : E} {t : ℝ} (ht : t ∈ Set.Icc 0 (O.length e))
    (hx : F.send x = O.atPos e t) :
    (B.push F).send x = (B.clock e).evaluation t := by
  exact (congrArg B.send hx).trans (B.agree _ _ ht)

end Bent
end Diagram
end KiwiLean.R412.Routing
