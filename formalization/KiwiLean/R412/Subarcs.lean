import KiwiLean.R412.HairTracks
import KiwiLean.R412.LocalLinks

/-!
# R412: refinements by translated subintervals

A piece keeps its original edge name and an arclength origin.
The translation preserves inverse slopes. We allow all old
track and new piece pairs as indices, leaving the incompatible
pairs empty rather than imposing a transversality convention.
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

variable {I U N : Type*}

structure Subarcs (w : E → ℝ) (I : Type*) where
  edge : I → E
  offset : I → ℝ
  length : I → ℝ
  positive : ∀ i, 0 < length i
  low : ∀ i, 0 ≤ offset i
  high : ∀ i, offset i + length i ≤ w (edge i)
  cover : ∀ e, ∀ t ∈ Set.Icc 0 (w e),
    ∃ i, edge i = e ∧ t - offset i ∈ Set.Icc 0 (length i)

namespace Subarcs

variable {w : E → ℝ} (A : Subarcs w I)

def atPos (P : E → ℝ → Y) (i : I) (s : ℝ) := P (A.edge i) (A.offset i + s)

theorem inside {i : I} {s : ℝ} (hs : s ∈ Set.Icc 0 (A.length i)) :
    A.offset i + s ∈ Set.Icc 0 (w (A.edge i)) :=
  ⟨add_nonneg (A.low i) hs.1,(add_le_add le_rfl hs.2).trans (A.high i)⟩

omit [MetricSpace Y] in
theorem covers {P : E → ℝ → Y} (h : ∀ y, ∃ e, ∃ s ∈ Set.Icc 0 (w e), y = P e s)
    (y : Y) : ∃ i, ∃ s ∈ Set.Icc 0 (A.length i), y = A.atPos P i s := by
  obtain ⟨e,s,hs,rfl⟩ := h y
  obtain ⟨i,rfl,ht⟩ := A.cover _ _ hs
  exact ⟨i,_,ht,by rw [atPos,add_comm,sub_add_cancel]⟩

theorem tracks {G : SimpleGraph X} {F : Interpolation G Y} {D : ℝ}
    {O : Host Y E} {T : Host Y I} (A : Subarcs O.length I)
    (hl : T.length = A.length) (hp : T.atPos = A.atPos O.atPos)
    (Q : Tracks F O D U) : Nonempty (Tracks F T D (U × I)) := by
  let v (i : U × I) := (Q.vertices i.1).filter (fun x =>
    A.edge i.2 = Q.edge i.1 ∧ Q.pos i.1 x - A.offset i.2 ∈ Set.Icc 0 (A.length i.2))
  refine ⟨⟨v,Prod.snd,fun i x => Q.pos i.1 x - A.offset i.2,?_,?_,?_⟩⟩
  · intro x
    obtain ⟨u,hu⟩ := Q.cover x
    obtain ⟨i,hi⟩ := A.cover _ _ (Q.image u x hu).1
    exact ⟨(u,i),mem_filter.mpr ⟨hu,hi⟩⟩
  · intro i x hx
    obtain ⟨hx',he,hh⟩ := mem_filter.mp hx
    rw [hl,hp,atPos,add_comm,sub_add_cancel,he]
    exact ⟨hh,(Q.image i.1 x hx').2⟩
  intro i x hx y hy
  rw [sub_sub_sub_cancel_right]
  exact Q.inverse i.1 _ (mem_filter.mp hx).1 _ (mem_filter.mp hy).1

end Subarcs
end KiwiLean.R412.Routing
