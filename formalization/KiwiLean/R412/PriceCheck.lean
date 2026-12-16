import KiwiLean.R412.PriceMeasure
import KiwiLean.R412.Rendered

/-!
# R412: the executable verifier for an arbitrary received layout

The static marked host is supplied with its orientation and its
proposed old-vertex map. All remaining path, length and distance
checks are executed before a candidate score can be returned. No
property of the preceding randomized run is used for soundness.
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 450000
namespace KiwiLean.R412.Routing.Frame
open Stretch.Cone.Run Scheme.Catalogue.Junctions

variable {V X F : Type*} {Y : Type} [Fintype F] [DecidableEq F] [Fintype X] [DecidableEq X]
    [Fintype V] [DecidableEq V] [Fintype Y] [DecidableEq Y]
    (Z : Frame X F) (D : Diagram Y F) (v : Y → X) (g : Adj V) (f : V → X) (N : ℕ)

def verify :=
  if Z.fixed D v && Z.goodFees N && Z.dominates g f then some (Z.measure g f) else none

variable {g} {G : SimpleGraph V} (hg : Represents g G) {q : ℚ}

include hg in
theorem verify_iff :
    Z.verify D v g f N = some q ↔
      Z.Placed D v ∧ Z.Fees N ∧ Function.Injective f ∧
        (∀ x y, Markers.gd G x y ≤ distance Z.net (f x) (f y)) ∧ Z.measure g f = q := by
  simp only [verify,ite_eq_iff,Bool.and_eq_true,Option.some.injEq,reduceCtorEq,and_false,
    or_false,Z.fixed_iff,Z.goodFees_iff]
  constructor
  · rintro ⟨⟨⟨hh,hp⟩,hd⟩,hq⟩
    obtain ⟨hi,hl⟩ := (Z.dominates_iff f hg hp.1).mp hd
    exact ⟨hh,hp,hi,hl,hq⟩
  rintro ⟨hh,hp,hi,hl,hq⟩
  exact ⟨⟨⟨hh,hp⟩,(Z.dominates_iff f hg hp.1).mpr ⟨hi,hl⟩⟩,hq⟩

variable {V₀ E₀ : Type*} {H : Diagram V₀ E₀}

include hg in
theorem verify_complete {K : ℝ} (hk : 0 ≤ K) (hp : Z.Placed D v)
    (hu : ∀ ⦃x y n⦄, Z.net x y n → n ≤ N)
    (hc : Certified H G f K Z) :
    ∃ q, Z.verify D v g f N = some q ∧ (q:ℝ) ≤ K := by
  obtain ⟨_,hpos,hi,hd⟩ := hc
  exact ⟨_,(Z.verify_iff D v f N hg).mpr
    ⟨hp,⟨hpos,hu⟩,hi,fun x y => (hd x y).1,rfl⟩,
    Z.measure_le f hg hpos hk (fun x y => (hd x y).2)⟩

variable [Fintype E₀] [DecidableEq E₀]

include hg in
theorem verify_sound (hc : G.Connected) {S : H.Split Y} {b : S.Gap → Bool}
    {T : Frame X S.Gap} (h : T.verify (S.diagram.turn b) v g f N = some q) :
    0 ≤ q ∧ T.Fees N ∧ Certified H G f q T := by
  obtain ⟨hh,hp,hi,hl,rfl⟩ := (T.verify_iff _ _ _ _ hg).mp h
  exact ⟨T.measure_nn _ _,hp,realizes H S b v T hh hp.1,hp.1,hi,
    fun x y => ⟨hl x y,T.measured f hg hp.1 hc x y⟩⟩

#print axioms verify_complete
#print axioms verify_sound
end KiwiLean.R412.Routing.Frame
