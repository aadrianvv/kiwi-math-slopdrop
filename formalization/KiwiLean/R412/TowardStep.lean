import KiwiLean.R412.SidePaths

/-!
# R412: the next edge of a split-tree walk

If no edge incident to v points toward w, the union of v and
all the opposite sides of its incident edges separates the cut
tree. This gives a next step, strictly decreasing the number
of remaining cuts, even for zero costs in the temporary tree.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R412.SplitTree

variable {V F : Type*} (Q : SplitTree V F)

def touches (e : F) (v : V) := Q.u e = v ∨ Q.v e = v

theorem touches_end (e : F) (b : Bool) : Q.touches e (Q.endAt e b) := by
  cases b
  · exact .inl rfl
  · exact .inr rfl

theorem step_towards {x y : V} (hne : x ≠ y) :
    ∃ e, Q.touches e x ∧ Q.side e x ≠ Q.side e y := by
  let R (w : V) := w = x ∨ ∃ e, Q.touches e x ∧ Q.side e x ≠ Q.side e w
  have he (f : F) : R (Q.u f) ↔ R (Q.v f) := by
    by_cases h : Q.touches f x
    · have hh (w : V) (hw : Q.touches f w) : R w := by
        rcases h with rfl|rfl <;> rcases hw with rfl|rfl
        · exact .inl rfl
        · exact .inr ⟨f,.inl rfl,by rw [Q.start,Q.finish]; decide⟩
        · exact .inr ⟨f,.inr rfl,by rw [Q.finish,Q.start]; decide⟩
        · exact .inl rfl
      exact iff_of_true (hh _ (.inl rfl)) (hh _ (.inr rfl))
    have hg (e : F) (hh : Q.touches e x) : Q.side e (Q.u f) = Q.side e (Q.v f) :=
      Q.other f e (by rintro rfl; contradiction)
    constructor
    · rintro (hu|⟨e,hh,ht⟩)
      · exact False.elim (h (.inl hu))
      exact .inr ⟨e,hh,by rw [← hg _ hh]; exact ht⟩
    rintro (hv|⟨e,hh,ht⟩)
    · exact False.elim (h (.inr hv))
    exact .inr ⟨e,hh,by rw [hg _ hh]; exact ht⟩
  have hy : R y := by
    by_contra ht
    obtain ⟨f,hf⟩ := Q.connected R x y (.inl rfl) ht
    exact hf (propext (he f))
  exact hy.resolve_left hne.symm

variable [Fintype F] {x y : V} {e : F}

def remaining (x y : V) := (univ.filter fun f => Q.side f x ≠ Q.side f y).card

theorem towards_drop (hx : Q.touches e x) (h : Q.side e x ≠ Q.side e y) :
    let z := Q.endAt e (Q.side e y)
    Q.remaining z y < Q.remaining x y ∧
    pdist Q.metric x y = Q.cost e + pdist Q.metric z y := by
  intro z
  have hv : Q.side e z = Q.side e y := Q.side_endAt _ _
  have hu (f : F) (hf : f ≠ e) : Q.side f x = Q.side f z := by
    rcases hx with rfl|rfl
    · exact Q.side_other_end hf false _
    · exact Q.side_other_end hf true _
  constructor
  · apply card_lt_card
    constructor
    · intro f hf
      obtain ⟨ha,hb⟩ := mem_filter.mp hf
      have hh : f ≠ e := by rintro rfl; contradiction
      exact mem_filter.mpr ⟨ha,by rw [hu _ hh]; exact hb⟩
    intro ht
    exact (mem_filter.mp (ht (mem_filter.mpr ⟨mem_univ _,h⟩))).2 hv
  · have hh := Q.across e y
    rcases hx with rfl|rfl <;> unfold z endAt <;>
      cases hy : Q.side e y <;> simp only [hy,Q.start,Q.finish,Bool.false_eq_true,
        ite_true,ite_false] at h hh ⊢ <;> first | contradiction | linarith

end KiwiLean.R412.SplitTree
