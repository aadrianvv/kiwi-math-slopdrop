import KiwiLean.R412.StarSources
import Mathlib.Data.List.Pairwise

/-!
# R412: the side-zero condition is stable under joining chart words

When the destination of every entry in the first block and the
source of every entry in the next are gates, all pairs across
the splice automatically pass the side test. The two orientations
of a pair use potentially different sides.
-/

set_option autoImplicit false
open Finset
noncomputable section

namespace KiwiLean.R412.Adaptive.Sheet

variable {X I B L E : Type*} {N : ℕ} (S : Sheet X I B L E N)

def SidePair (a c : E × X × X) :=
  ∃ u : Bool,
    (10*S.D < (S.ruler c.1).side u c.2.1 → (S.ruler a.1).attached a.2.1) ∧
    (10*S.D < (S.ruler c.1).side u c.2.2 → (S.ruler a.1).attached a.2.2)

def BothSides (a c : E × X × X) := S.SidePair a c ∧ S.SidePair c a

def FirstEnds (w : ChartWord X E) := ∀ t ∈ w, (S.ruler t.1).endpoint t.2.1

def LastEnds (w : ChartWord X E) := ∀ t ∈ w, (S.ruler t.1).endpoint t.2.2

theorem sides_iff (w : ChartWord X E) :
    S.Sides w.parts ↔ w.Pairwise S.BothSides := by
  rw [List.pairwise_iff_get]
  constructor
  · intro h i j hij
    exact ⟨h i j hij.ne,h j i hij.ne'⟩
  · intro h i j hij
    change S.SidePair (w.get i) (w.get j)
    rcases lt_or_gt_of_ne hij with h'|h'
    · exact (h i j h').1
    · exact (h j i h').2

variable {S}

theorem close_side {e : E} {x : X} (h : (S.ruler e).endpoint x) :
    ∃ u, (S.ruler e).side u x ≤ 10*S.D := by
  have hd := (S.ruler e).hd
  rcases h with rfl|rfl
  · exact ⟨true,by simp [Ruler.side,(S.ruler e).origin,hd.le]⟩
  · exact ⟨false,by simp [Ruler.side,hd.le]⟩

theorem splice {a c : E × X × X} (ha : (S.ruler a.1).endpoint a.2.2)
    (hc : (S.ruler c.1).endpoint c.2.1) : S.BothSides a c := by
  obtain ⟨u,hu⟩ := close_side ha
  obtain ⟨v,hv⟩ := close_side hc
  exact ⟨⟨v,fun h => (hv.not_gt h).elim,fun _ => ⟨_,ha,.inl rfl⟩⟩,
    ⟨u,fun _ => ⟨_,hc,.inl rfl⟩,fun h => (hu.not_gt h).elim⟩⟩

theorem splice_many {u v w : ChartWord X E} (hu : u.Pairwise S.BothSides)
    (hw : w.Pairwise S.BothSides) (hu' : S.LastEnds u)
    (hv₁ : S.FirstEnds v) (hv₂ : S.LastEnds v) (hw' : S.FirstEnds w) :
    (u ++ v ++ w).Pairwise S.BothSides := by
  have hv : v.Pairwise S.BothSides := List.pairwise_of_forall_mem_list
    (fun _ ha _ hc => splice (hv₂ _ ha) (hv₁ _ hc))
  rw [List.pairwise_append,List.pairwise_append]
  refine ⟨⟨hu,hv,fun _ ha _ hc => splice (hu' _ ha) (hv₁ _ hc)⟩,
    hw,fun a ha c hc => splice ?_ (hw' _ hc)⟩
  exact (List.mem_append.mp ha).elim (hu' a) (hv₂ a)

end KiwiLean.R412.Adaptive.Sheet
