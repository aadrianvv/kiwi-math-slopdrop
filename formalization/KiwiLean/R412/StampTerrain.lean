import KiwiLean.R412.StampTransition
import KiwiLean.R412.Terrain

/-!
# R412: the exact input needed from the graph-only labels

A corrected label can differ from the physical stamp only on
the interior of a single long edge, at graph distance at most
D from its mark. By alignment, a point so corrected has no
other interval representation. This supplies all tag and
order requirements of the finite halo construction.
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

namespace Stamps

variable (T : H.Stamps S C O F)

def fits (tag : X → C) (D : ℝ) (x : X) :=
  tag x = T.stamp (F.send x) ∨ ∃ e ∉ S, ∃ t ∈ Set.Ioo 0 (O.length e),
    F.send x = O.atPos e t ∧ T.sectors.atNode (tag x) e ∧ gd G x (T.mark e) ≤ D

variable {tag : X → C}

theorem correct (hh : T.fits tag D x) (ht : t ∈ Set.Icc 0 (O.length e))
    (hx : F.send x = O.atPos e t) :
    tag x = T.side e t ∨ (T.sectors.atNode (tag x) e ∧ gd G x (T.mark e) ≤ D) := by
  rcases hh with hh|⟨f,_,s,hs,hf,h₁,h₂⟩
  · exact .inl (hh.trans ((congrArg T.stamp hx).trans (T.stamp_at ht)))
  rcases T.intrinsic.aligned f s (Set.Ioo_subset_Icc_self hs) e t ht (hf.symm.trans hx)
    with ⟨rfl,_⟩|⟨u,hu,_⟩
  · exact .inr ⟨h₁,h₂⟩
  rcases hu with ⟨h,_⟩|⟨h,_⟩
  · exact (hs.1.ne' h).elim
  exact (hs.2.ne h).elim

def terrain (tag : X → C) (D R : ℝ)
    (hc : G.Connected) (hd : 1 ≤ D) (hr : 4*D ≤ R)
    (hp : ∀ u, tag (T.port u) = T.sectors.tag u)
    (hinv : ∀ x y, dist (F.send x) (F.send y) ≤ 5 → gd G x y ≤ D)
    (hh : ∀ x, T.fits tag D x)
    (hm : ∀ a, (∀ x, gd G a x ≤ R+1 → tag x = tag a) ∨
      ∃ f ∉ S, ∀ x, gd G a x ≤ R+1 →
        (∃ t ∈ Set.Ioo 0 (O.length f), F.send x = O.atPos f t) ∧
        ∀ u, R+1 < gd G x (T.port u)) :
    H.Terrain S C O F D R where
  sectors := T.sectors
  tag := tag
  port := T.port
  peg := hp
  mark := T.mark
  time := T.time
  intrinsic := T.intrinsic
  connected := hc
  unit := hd
  radius := hr
  inverse := hinv
  seam := T.seam
  position x e t ht hx := by
    rcases T.correct (hh x) ht hx with h|h
    · rw [h,side]
      split
      · exact .inl rfl
      exact .inr rfl
    exact h.1
  orientation _ _ x _ ht hx := by
    rcases T.correct (hh x) ht hx with h|h
    · exact ⟨fun hl => .inl (h.trans (ite_eq_left hl.le)),
        fun hr => .inl (h.trans (ite_eq_right hr.not_ge))⟩
    exact ⟨fun _ => .inr h.2,fun _ => .inr h.2⟩
  mixed := hm

end Stamps
end Diagram
end KiwiLean.R412.Routing
