import KiwiLean.R412.OuterEnds
import KiwiLean.R412.SocketOrientation

/-!
# R412: boundary vertices of an incident star

Every star uses the physical pins with no extra vertices.
The side of a pin is defined by a cut in the finite graph.
For a long edge, all vertices with the observed local label
lie on its local side, including isolated short components.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 512
set_option maxHeartbeats 600000
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {V E X Y C : Type*} [MetricSpace Y]

namespace Diagram

variable {H : Diagram V E} {O : Host Y E} {p : V → Y} {e f k : E} {A S : Finset E}
  {u v : V} {s t : ℝ} {a b : Y}

namespace Sectors

variable [Fintype E] {c : C} (P : H.Sectors S C)

def corner (c : C) (u : V) := ∃ f ∈ P.star c, H.meets f u

theorem connected {v : V} (hu : P.corner c u) (hv : P.corner c v) :
    H.Linked (P.star c) u v := by
  obtain ⟨e,he,h₁⟩ := hu
  obtain ⟨f,hf,h₂⟩ := hv
  have hs : H.Linked (P.star c) u (H.src e) := by
    rcases h₁ with rfl|rfl
    · exact .refl _
    exact (Linked.edge he).symm
  have ht : H.Linked (P.star c) (H.src f) v := by
    rcases h₂ with rfl|rfl
    · exact .refl _
    exact .edge hf
  exact hs.trans ((P.corners he hf).trans ht)

def opposite (c : C) (e : E) (u : V) := decide (¬ H.leftOf (P.star c) e u)

def foot (c : C) (e : E) (u : V) := if P.opposite c e u then H.dst e else H.src e

theorem start (e : E) : P.opposite c e (H.src e) = false := by
  simp [opposite,left_of_src]

theorem finish (h : P.atNode c e) : P.opposite c e (H.dst e) = true := by
  simp [opposite,(P.acyclic c).not_left (P.mem_star.mpr h)]

theorem other (h : P.atNode c f) (hn : f ≠ e) :
    P.opposite c e (H.src f) = P.opposite c e (H.dst f) := by
  simp only [opposite,left_other (P.mem_star.mpr h) hn]

theorem picks (c : C) (e : E) (u : V) : H.meets e (P.foot c e u) := by
  unfold foot
  split
  · exact .inr rfl
  exact .inl rfl

theorem foot_other (h : P.atNode c f) (hn : f ≠ e) :
    P.foot c e (H.src f) = P.foot c e (H.dst f) := by
  rw [foot,foot,P.other h hn]

theorem foot_local (hu : P.tag u = c) (h : P.atNode c e) (he : e ∉ S) :
    P.foot c e u = P.nearEnd c e := by
  have hh (f : E) (hf : f ∈ S) (hv : P.tag (H.src f) = c) :
      P.foot c e (H.src f) = P.foot c e (H.dst f) :=
    P.foot_other (.inl hv) (fun hx => he (hx ▸ hf))
  let v := P.nearEnd c e
  have hv : P.tag v = c := (P.tip_link (P.mem_star.mpr h)).2
  have hl := (P.fibre u v).mp (hu.trans hv.symm)
  have heq : P.foot c e v = v := by
    unfold v nearEnd
    split
    · rw [foot,P.start]; rfl
    rw [foot,P.finish h]; rfl
  have hs := hl (fun z => P.tag z = c ∧ P.foot c e z = v) (by
    intro f hf
    change P.tag (H.src f) = c ∧ _ ↔ P.tag (H.dst f) = c ∧ _
    rw [← P.short hf]
    exact and_congr_right (fun ht => by rw [hh f hf ht]))
  exact (hs.mpr ⟨hv,heq⟩).2

theorem pin_at (B : H.Intrinsic O p) (c : C) (e : E) (u : V) :
    O.atPos e (H.pinValue (P.star c) O.length e u) = p (P.foot c e u) := by
  by_cases hh : H.leftOf (P.star c) e u
  · simp [pinValue,hh,foot,opposite,B.start]
  simp [pinValue,hh,foot,opposite,B.finish]

end Sectors
end Diagram
end KiwiLean.R412.Routing
