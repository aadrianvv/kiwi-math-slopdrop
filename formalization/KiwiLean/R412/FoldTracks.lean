import KiwiLean.R412.WindowTour

/-!
# R412: preimages of unit target balls after folding

A track is one monotone passage of an old edge through a new
edge, or a singleton for a newly attached auxiliary vertex.
The inverse slope estimate on each track suffices, even if an
old edge visits a new edge more than once. We use three intervals
per track and cover closed unit balls, including their boundaries.
-/

set_option autoImplicit false
open Finset SimpleGraph
open scoped Classical
noncomputable section

namespace KiwiLean.R412.Routing
open Adaptive Markers

variable {X Y E U : Type*} [Fintype X] [MetricSpace Y] {G : SimpleGraph X}
  {F : Interpolation G Y} {T : Host Y E} {D : ℝ}

def samples (F : Interpolation G Y) (y : Y) : Finset X :=
  univ.filter fun x => dist (F.send x) y ≤ 1

structure Tracks (F : Interpolation G Y) (T : Host Y E) (D : ℝ) (U : Type*) where
  vertices : U → Finset X
  edge : U → E
  pos : U → X → ℝ
  cover : ∀ x, ∃ u, x ∈ vertices u
  image : ∀ u, ∀ x ∈ vertices u,
    pos u x ∈ Set.Icc 0 (T.length (edge u)) ∧ F.send x = T.atPos (edge u) (pos u x)
  inverse : ∀ u, ∀ x ∈ vertices u, ∀ z ∈ vertices u,
    gd G x z ≤ D/2 * |pos u x - pos u z|

namespace Tracks

variable (A : Tracks F T D U)

def piece (u : U) (c : ℝ) :=
  (A.vertices u).filter fun x => |A.pos u x - c| ≤ 1

omit [Fintype X] in
theorem segment (hd : 0 ≤ D) (u : U) (c : ℝ) : Segment G (A.piece u c) D := by
  refine ⟨fun x => D/2*(A.pos u x-c+1),?_,?_⟩
  · intro x hx
    obtain ⟨hl,hu⟩ := abs_le.mp (mem_filter.mp hx).2
    exact ⟨mul_nonneg (by positivity) (by linarith),by nlinarith⟩
  · intro x hx z hz
    refine (A.inverse u x (mem_filter.mp hx).1 z (mem_filter.mp hz).1).trans ?_
    rw [← mul_sub,show A.pos u x-c+1 - (A.pos u z-c+1) = A.pos u x-A.pos u z by ring,
      abs_mul,abs_of_nonneg (show 0 ≤ D/2 by positivity)]

include A in
theorem pieces [Fintype U] (hd : 0 ≤ D) (y : Y) :
    Pieces G (samples F y) (3*Fintype.card U) D := by
  obtain ⟨e,a,ha,rfl⟩ := T.cover y
  let c (u : U) (i : Fin 3) := if i = 0 then 0 else if i = 1 then T.length (A.edge u) else a
  let f (i : U × Fin 3) := A.piece i.1 (c i.1 i.2)
  refine ⟨univ.image f,?_,?_,?_⟩
  · have hh := card_image_le (s := univ) (f := f)
    rw [card_univ,Fintype.card_prod,Fintype.card_fin,mul_comm] at hh
    exact_mod_cast hh
  · intro x hx
    obtain ⟨u,hu⟩ := A.cover x
    obtain ⟨hp,he⟩ := A.image u x hu
    have hh := (mem_filter.mp hx).2
    rw [he] at hh
    have h := (T.exit (A.edge u) (A.pos u x) hp e a ha).trans hh
    have hs : ∃ i : Fin 3, |A.pos u x - c u i| ≤ 1 := by
      rcases min_le_iff.mp h with h|h
      · rcases min_le_iff.mp h with h|h
        · exact ⟨0,by simp [c,abs_of_nonneg hp.1,h]⟩
        · exact ⟨1,by simp [c,abs_of_nonpos (sub_nonpos.mpr hp.2)]; linarith⟩
      exact ⟨2,by simpa [c] using h⟩
    obtain ⟨i,hi⟩ := hs
    exact ⟨f (u,i),mem_image_of_mem _ (mem_univ _),mem_filter.mpr ⟨hu,hi⟩⟩
  · intro S hS
    obtain ⟨i,_,rfl⟩ := mem_image.mp hS
    exact A.segment hd _ _

end Tracks

end KiwiLean.R412.Routing
