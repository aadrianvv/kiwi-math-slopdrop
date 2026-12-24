import KiwiLean.R412.SectorForest
import KiwiLean.R412.HaloMetric
import KiwiLean.R412.Interpolation

/-!
# R412: the physical data used in the support calculations

The intervals and stars here are those of the finite graph,
not of a cover. The only possible tag error along a long
interval is confined to a graph neighborhood of its mark.
The mixed-ball hypothesis describes that same finite geometry.
No lifted distances or projections are supplied.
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

variable {G : SimpleGraph X} {F : Interpolation G Y} {D R : ℝ} {x y z : X}

structure Terrain (H : Diagram V E) (S : Finset E) (C : Type*)
    (O : Host Y E) (F : Interpolation G Y) (D R : ℝ) where
  sectors : H.Sectors S C
  tag : X → C
  port : V → X
  peg : ∀ u, tag (port u) = sectors.tag u
  mark : E → X
  time : E → ℝ
  intrinsic : H.Intrinsic O (F.send ∘ port)
  connected : G.Connected
  unit : 1 ≤ D
  radius : 4*D ≤ R
  inverse : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd G x y ≤ D
  seam : ∀ e ∉ S, 10 < time e ∧ time e + 10 < O.length e ∧
    O.atPos e (time e) = F.send (mark e)
  position : ∀ x e, ∀ t ∈ Set.Icc 0 (O.length e), F.send x = O.atPos e t →
    sectors.atNode (tag x) e
  orientation : ∀ e ∉ S, ∀ x t, t ∈ Set.Icc 0 (O.length e) → F.send x = O.atPos e t →
    (t < time e → tag x = sectors.tag (H.src e) ∨ gd G x (mark e) ≤ D) ∧
    (time e < t → tag x = sectors.tag (H.dst e) ∨ gd G x (mark e) ≤ D)
  mixed : ∀ a, (∀ x, gd G a x ≤ R+1 → tag x = tag a) ∨
    ∃ f ∉ S, ∀ x, gd G a x ≤ R+1 →
      (∃ t ∈ Set.Ioo 0 (O.length f), F.send x = O.atPos f t) ∧
      ∀ u, R+1 < gd G x (port u)

namespace Terrain

variable (T : H.Terrain S C O F D R)

def core (e : E) := {x | T.sectors.atNode (T.tag x) e}

theorem left (e : E) : T.port (H.src e) ∈ T.core e := .inl (T.peg _).symm

theorem right (e : E) : T.port (H.dst e) ∈ T.core e := .inr (T.peg _).symm

include T in
theorem big (he : e ∉ S) : 20 < O.length e := by
  linarith [(T.seam e he).1,(T.seam e he).2.1]

theorem same (h : gd G x (T.port u) ≤ D) : T.tag x = T.sectors.tag u := by
  rcases T.mixed x with h'|⟨f,_,h'⟩
  · exact (h' _ (by linarith [T.radius,T.unit] : gd G x (T.port u) ≤ R+1)).symm.trans (T.peg _)
  have hn := (h' x (by rw [gd_self]; linarith [T.radius,T.unit])).2 u
  linarith [T.radius,T.unit]

theorem port_far (hx : x ∉ T.core e) :
    D < gd G x (T.port (H.src e)) ∧ D < gd G x (T.port (H.dst e)) :=
  ⟨lt_of_not_ge fun h => hx (.inl (T.same h).symm),
   lt_of_not_ge fun h => hx (.inr (T.same h).symm)⟩

theorem start (e : E) : F.send (T.port (H.src e)) = O.atPos e 0 :=
  (T.intrinsic.start e).symm

theorem finish (e : E) : F.send (T.port (H.dst e)) = O.atPos e (O.length e) :=
  (T.intrinsic.finish e).symm

theorem written (e : E) (ht : t ∈ Set.Icc 0 (O.length e)) (h : F.send x = O.atPos e t) :
    x ∈ T.core e := T.position x e t ht h

end Terrain
end Diagram
end KiwiLean.R412.Routing
