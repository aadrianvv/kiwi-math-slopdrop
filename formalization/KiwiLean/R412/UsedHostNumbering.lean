import KiwiLean.R412.IntervalPoints
import KiwiLean.R412.UsedSubdiagram

/-!
## the used graph may have standard finite labels

A reindexing changes no distances. In particular it changes
neither the metric space of the used witness nor its source
interpolation. This allows a fixed finite search over endpoints
rather than a choice over arbitrary vertex and edge types.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive

variable {V E V' E' Y : Type*} (i : V ≃ V') (j : E ≃ E')

theorem Journey.rename {w : E → ℝ} {a : E → ℝ → Y} {x y : Y} {d : ℝ}
    (h : Journey w a x y d) : Journey (w ∘ j.symm) (a ∘ j.symm) x y d := by
  induction h with
  | stay => exact .stay _
  | step e s t hs ht =>
    have he := Journey.step (w := w ∘ j.symm) (f := a ∘ j.symm)
      (j e) s t (by simpa using hs) (by simpa using ht)
    simpa using he
  | join _ _ ih ih' => exact .join ih ih'

namespace Diagram

def number (H : Diagram V E) : Diagram V' E' :=
  ⟨i ∘ H.src ∘ j.symm,i ∘ H.dst ∘ j.symm⟩

def numberInto (H : Diagram V E) : (H.number i j).IncidenceEmbedding H where
  vertex := i.symm.toEmbedding
  edge := j.symm.toEmbedding
  src _ := i.symm_apply_apply _
  dst _ := i.symm_apply_apply _

variable {H : Diagram V E} {u : V} {e : E} {w : E → ℝ} {s : ℝ}

theorem Whole.number [Fintype E] [Fintype E'] (h : H.Whole) : (H.number i j).Whole := by
  intro x y P hp
  have hh : H.Stable univ (P ∘ i) := by
    intro e _
    have h₀ := hp (j e) (mem_univ _)
    change P (i (H.src (j.symm (j e)))) ↔ P (i (H.dst (j.symm (j e)))) at h₀
    rw [j.symm_apply_apply] at h₀
    exact h₀
  simpa only [Function.comp_apply,Equiv.apply_symm_apply] using h (i.symm x) (i.symm y) _ hh

theorem Tip.number (h : H.Tip w e s u) :
    (H.number i j).Tip (w ∘ j.symm) (j e) s (i u) := by
  change (s = 0 ∧ i (H.src (j.symm (j e))) = i u) ∨
    (s = w (j.symm (j e)) ∧ i (H.dst (j.symm (j e))) = i u)
  rw [j.symm_apply_apply]
  rcases h with ⟨ht,hu⟩|⟨ht,hu⟩
  · exact .inl ⟨ht,congrArg i hu⟩
  exact .inr ⟨ht,congrArg i hu⟩

variable [MetricSpace Y]

def numberedHost (O : Host Y E) : Host Y E' where
  length := O.length ∘ j.symm
  atPos := O.atPos ∘ j.symm
  lip _ := O.lip _
  cover y := by
    obtain ⟨e,t,ht,hf⟩ := O.cover y
    exact ⟨j e,t,by simpa using ht,by simpa using hf⟩
  exit e s hs a t ht := O.exit _ _ hs _ _ ht

theorem Intrinsic.number {O : Host Y E} {p : V → Y} (A : H.Intrinsic O p) :
    (H.number i j).Intrinsic (numberedHost j O) (p ∘ i.symm) where
  nn _ := A.nn _
  start e := by
    change O.atPos (j.symm e) 0 = p (i.symm (i (H.src (j.symm e))))
    rw [i.symm_apply_apply]
    exact A.start _
  finish e := by
    change O.atPos (j.symm e) (O.length (j.symm e)) = p (i.symm (i (H.dst (j.symm e))))
    rw [i.symm_apply_apply]
    exact A.finish _
  positive _ := A.positive _
  aligned := by
    intro e s hs f t ht ha
    obtain ⟨e,rfl⟩ := j.surjective e
    obtain ⟨f,rfl⟩ := j.surjective f
    simp only [numberedHost,Function.comp_apply,Equiv.symm_apply_apply] at hs ht ha
    rcases A.aligned _ _ hs _ _ ht ha with ⟨he,hst⟩|⟨v,hv,hu⟩
    · exact .inl ⟨congrArg j he,hst⟩
    exact .inr ⟨i v,hv.number i j,hu.number i j⟩
  approx x y r hr := by
    obtain ⟨d,hd,hj⟩ := A.approx x y r hr
    exact ⟨d,hd,hj.rename j⟩

end Diagram
end KiwiLean.R412.Routing
end

#print axioms KiwiLean.R412.Routing.Diagram.Whole.number
#print axioms KiwiLean.R412.Routing.Diagram.Intrinsic.number
