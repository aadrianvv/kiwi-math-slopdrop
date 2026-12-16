import KiwiLean.R412.CatalogueChosen
import KiwiLean.R412.RationalTemporary

/-!
# R412: computed positions agree with the simultaneous route witnesses
-/

set_option autoImplicit false
set_option synthInstance.maxSize 3072
set_option maxHeartbeats 1300000
open scoped Classical
namespace KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
open Adaptive Bump Perturbation Perturbation.Exact

variable {X J I : Type*} {B L E : Type} [Fintype L] {R : Scheme X J I B L E}
    [Fintype X] [Fintype E] [Fintype J] [Fintype I] [Nonempty I] [DecidableEq L]
    [Fintype B] [DecidableEq B] [DecidableEq E] {C : R.Catalogue} (N : C.Junctions)
    {T : R.Trial} {H : R.LocalTests} {s : R.Rounded} (hs : T.Explains s.report)
    {W : Series T.D (levels (Fintype.card X)) R.M}
    {r : List C.Pick}

include hs

theorem displayed (D : C.Choice T H W s.grid)
    (h : ∀ x, ∃ t, s.locate N.flags name x r = some (D.pick x,t) ∧ (t:ℝ) = D.t x) :
    (s.display N.flags name r).Depicts (N.table D) := by
  constructor
  · intro e x
    obtain ⟨_,hl,_⟩ := h x
    rw [s.member _ _ _ hl e]
    simp only [N.flags_iff,table]
    rfl
  · intro e x
    obtain ⟨t,hl,he⟩ := h x
    rw [s.coord _ _ _ hl e]
    simp only [N.flags_iff,table]
    split
    · rw [Rat.cast_mul,hs.reads.amp,hs.reads.score]
    rw [name,hs.global_eq _ _ H,he]
    rfl
  intro e
  change ((s.report.S.amp*s.report.S.length e:ℚ):ℝ) = R.amp*T.length e
  rw [Rat.cast_mul,hs.reads.amp,hs.reads.length]

theorem display_ready (H : R.LocalTests) (hw : W.color = s.colors) (hr : ∀ a, a ∈ r)
    (ht : TreeList R.graph R.trees R.W) (U : R.Pins) (K : R.Collars)
    (ha : ∃ u, R.aux u) (h : ¬T.crowded W (C.jobs T H) C.radius s.grid) :
    ∃ D : C.Choice T H W s.grid, N.Ready D ∧ (s.display N.flags name r).Depicts (N.table D) := by
  obtain ⟨D,hD,hh⟩ := N.chosen_ready H hs hw hr ht U K ha h
  exact ⟨D,hD,N.displayed hs D hh⟩

#print axioms display_ready
end KiwiLean.R412.Routing.Scheme.Catalogue.Junctions
