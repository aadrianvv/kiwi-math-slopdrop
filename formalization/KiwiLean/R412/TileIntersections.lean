import KiwiLean.R412.ThreePieces

/-!
# R412: the only new identifications are the two cut points

Equality of original edge names narrows down to one old short
edge or to two tiles in a single tripled interval. In the latter
case adjacent closed tiles meet in their common endpoint, and
nonadjacent tiles are separated by the intervening positive gap.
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

namespace Diagram.Incisions

variable {S : Finset E} {w : E → ℝ} (C : Incisions w S)

variable (H : Diagram V E)

theorem initial {i : Cells S} (hi : C.low i = 0) :
    (split H S).src i = .inl (H.src (base i)) := by
  rcases i with i|⟨l,k⟩
  · rfl
  fin_cases k
  · rfl
  · exact ((C.left l).ne' hi).elim
  exact (((C.left l).trans (C.ord l)).ne' hi).elim

theorem final {i : Cells S} (hi : C.high i = w (base i)) :
    (split H S).dst i = .inl (H.dst (base i)) := by
  rcases i with i|⟨l,k⟩
  · rfl
  fin_cases k
  · exact (((C.ord l).trans (C.right l)).ne hi).elim
  · exact ((C.right l).ne hi).elim
  rfl

theorem old_tip (i : Cells S) (s : ℝ) (hs : s ∈ Set.Icc 0 (C.arcs.length i)) (u : V)
    (ht : H.Tip w (C.arcs.edge i) (C.arcs.offset i+s) u) :
    (split H S).Tip C.arcs.length i s (.inl u) := by
  change s ∈ Set.Icc 0 (C.high i-C.low i) at hs
  change H.Tip w (base i) (C.low i+s) u at ht
  obtain ⟨hl,_,hr⟩ := C.ranges i
  rcases ht with ⟨ht,rfl⟩|⟨ht,rfl⟩
  · exact .inl ⟨by linarith [hs.1],C.initial H (by linarith [hs.1])⟩
  exact .inr ⟨show s = C.high i-C.low i by linarith [hs.2],C.final H (by linarith [hs.2])⟩

theorem later (l : Long S) {j k : Fin 3} (h : j < k) :
    C.high (.inr (l,j)) < C.low (.inr (l,k)) ∨
    (C.high (.inr (l,j)) = C.low (.inr (l,k)) ∧
     (split H S).dst (.inr (l,j)) = (split H S).src (.inr (l,k))) := by
  fin_cases j <;> fin_cases k <;> try contradiction
  · exact .inr ⟨rfl,rfl⟩
  · exact .inl (C.ord l)
  exact .inr ⟨rfl,rfl⟩

theorem ordered {l : Long S} {j k : Fin 3} (h : j < k)
    {s t : ℝ} (hs : s ∈ Set.Icc 0 (C.arcs.length (.inr (l,j))))
    (ht : t ∈ Set.Icc 0 (C.arcs.length (.inr (l,k))))
    (he : C.arcs.offset (.inr (l,j)) + s = C.arcs.offset (.inr (l,k)) + t) :
    ∃ u, (split H S).Tip C.arcs.length (.inr (l,j)) s u ∧
      (split H S).Tip C.arcs.length (.inr (l,k)) t u := by
  have hh : s ≤ C.high (.inr (l,j)) - C.low (.inr (l,j)) := hs.2
  change C.low (.inr (l,j))+s = C.low (.inr (l,k))+t at he
  rcases C.later H l h with h'|⟨h₁,h₂⟩
  · linarith [ht.1]
  refine ⟨_,.inr ⟨?_,rfl⟩,.inl ⟨?_,h₂.symm⟩⟩
  · change s = C.high (.inr (l,j))-C.low (.inr (l,j))
    linarith [ht.1]
  linarith [ht.1]

theorem overlap (i : Cells S) (s : ℝ) (hs : s ∈ Set.Icc 0 (C.arcs.length i))
    (k : Cells S) (t : ℝ) (ht : t ∈ Set.Icc 0 (C.arcs.length k))
    (hb : C.arcs.edge i = C.arcs.edge k)
    (he : C.arcs.offset i+s = C.arcs.offset k+t) :
    (i = k ∧ s = t) ∨ ∃ u, (split H S).Tip C.arcs.length i s u ∧
      (split H S).Tip C.arcs.length k t u := by
  rcases i with i|⟨l,i⟩ <;> rcases k with k|⟨f,k⟩
  · have hh : i = k := Subtype.ext hb
    subst k
    exact .inl ⟨rfl,add_left_cancel he⟩
  · exact (f.property ((show i.val = f.val from hb) ▸ i.property)).elim
  · exact (l.property ((show l.val = k.val from hb).symm ▸ k.property)).elim
  have hh : l = f := Subtype.ext hb
  subst f
  rcases lt_trichotomy i k with h|rfl|h
  · exact .inr (C.ordered H h hs ht he)
  · exact .inl ⟨rfl,add_left_cancel he⟩
  obtain ⟨u,h₁,h₂⟩ := C.ordered H h ht hs he.symm
  exact .inr ⟨u,h₂,h₁⟩

end Diagram.Incisions
end KiwiLean.R412.Routing
