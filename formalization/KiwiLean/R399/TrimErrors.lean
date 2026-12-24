import KiwiLean.R399.Projection

/-!
# R399 §3: turning a small average loss into a diameter bound

Separate all rows with more than k errors. For a row with more than k²
errors include k+1 error positions as well, so it cannot collide with
a row having at most k errors. Predictions need only depend on the
sample group, not be actual members of that group.
-/

set_option autoImplicit false
open Finset
open scoped Classical
noncomputable section

namespace KiwiLean.R399.Projection

variable {C R : Type*} (row : R → C → Prop) (F : Finset R) (X : Finset C)

/-- A family of distinct binary rows has a distinguishing sample no
larger than the family. When inserting a new row there is at most one
old row it can still agree with. -/
theorem distinguish (hinj : Set.InjOn (trace row X) F) :
    ∃ Y ⊆ X, Y.card ≤ F.card ∧ ∀ u ∈ F, ∀ v ∈ F, Agree row Y u v → u = v := by
  induction F using Finset.induction_on with
  | empty => exact ⟨∅,empty_subset _,le_rfl,by simp⟩
  | @insert a F ha ih =>
    obtain ⟨Y,hY,hc,hy⟩ := ih (hinj.mono (coe_subset.mpr (subset_insert a F)))
    have hh : ∃ Z ⊆ X, Y ⊆ Z ∧ Z.card ≤ F.card+1 ∧ ∀ v ∈ F, ¬Agree row Z a v := by
      by_cases h : ∃ u ∈ F, Agree row Y a u
      · obtain ⟨u,hu,heu⟩ := h
        have hne : ¬Agree row X a u := fun h =>
          ha ((hinj (mem_insert_self _ _) (mem_insert_of_mem hu)
            ((agree_iff_trace _).mp h)) ▸ hu)
        unfold Agree at hne
        push Not at hne
        obtain ⟨x,hx,hx'⟩ := hne
        refine ⟨insert x Y,insert_subset hx hY,subset_insert _ _,
          (card_insert_le _ _).trans (Nat.succ_le_succ hc),?_⟩
        intro v hv hev
        have huv := hy u hu v hv fun y hy' =>
          (heu y hy').symm.trans (hev y (mem_insert_of_mem hy'))
        exact hx' (huv.symm ▸ hev x (mem_insert_self _ _))
      · exact ⟨Y,hY,Subset.rfl,Nat.le_succ_of_le hc,fun v hv he => h ⟨v,hv,he⟩⟩
    obtain ⟨Z,hZ,hYZ,hc',hz⟩ := hh
    refine ⟨Z,hZ,by rwa [card_insert_of_notMem ha],?_⟩
    intro u huins v hvins he
    rcases mem_insert.mp huins with rfl | hu
    · rcases mem_insert.mp hvins with rfl | hv
      · rfl
      · exact (hz _ hv he).elim
    · rcases mem_insert.mp hvins with rfl | hv
      · exact (hz _ hu (fun x hx => (he x hx).symm)).elim
      · exact hy u hu v hv (fun x hx => he x (hYZ hx))

private theorem extra (k : ℕ) (D : Finset C) :
    ∃ E ⊆ D, k * E.card ≤ 2 * D.card ∧ (k^2 < D.card → k < E.card) := by
  by_cases h : k^2 < D.card
  · have hs : k ≤ k^2 := Nat.le_self_pow (by decide) k
    obtain ⟨E,hE⟩ := powersetCard_nonempty.mpr (show k+1 ≤ D.card by omega)
    obtain ⟨he,hc⟩ := mem_powersetCard.mp hE
    refine ⟨E,he,?_,by omega⟩
    rw [hc,Nat.mul_add,Nat.mul_one,← sq]
    omega
  · exact ⟨∅,empty_subset _,by simp,fun hh => (h hh).elim⟩

theorem error_union {S : Finset C} {u v : R} (h : Agree row S u v) :
    disagree row X u v ⊆ errors row F X S u ∪ errors row F X S v := by
  intro x hx
  obtain ⟨hx,hd⟩ := (mem_disagree _).mp hx
  have hn : x ∉ S := fun hs => hd (h x hs)
  rw [mem_union,mem_errors,mem_errors, (agree_iff_trace row).mp h]
  by_cases hu : row u x = predict row F S (trace row S v) x
  · exact Or.inr ⟨hx,hn,fun hv => hd (hu.trans hv.symm)⟩
  · exact Or.inl ⟨hx,hn,hu⟩

/-- The extra sample cost times k is at most three times total loss. -/
theorem trim {S : Finset C} (hS : S ⊆ X) (hinj : Set.InjOn (trace row X) F) (k : ℕ) :
    ∃ B ⊆ X, S ⊆ B ∧
      k * B.card ≤ k * S.card + 3 * (∑ u ∈ F, (errors row F X S u).card) ∧
      ∀ u ∈ F, ∀ v ∈ F, Agree row B u v → (disagree row X u v).card ≤ 2*k^2 := by
  let D := errors row F X S
  let A := F.filter fun u => k < (D u).card
  obtain ⟨Y,hY,hc,hy⟩ := distinguish row A X (hinj.mono (coe_subset.mpr (filter_subset _ _)))
  obtain ⟨E,hE⟩ := Classical.axiomOfChoice fun u => extra k (D u)
  let B := (S ∪ Y) ∪ F.biUnion E
  have hSB : S ⊆ B := subset_union_left.trans subset_union_left
  have hYB : Y ⊆ B := subset_union_right.trans subset_union_left
  have hEB (u : R) (hu : u ∈ F) : E u ⊆ B :=
    fun x hx => mem_union_right _ (mem_biUnion.mpr ⟨u,hu,hx⟩)
  have hBX : B ⊆ X := by
    refine union_subset (union_subset hS hY) (biUnion_subset.mpr fun u _ x hx => ?_)
    exact ((mem_errors row F X S).mp ((hE u).1 hx)).1
  refine ⟨B,hBX,hSB,?_,?_⟩
  · have h₁ : k * Y.card ≤ ∑ u ∈ F, (D u).card := by
      calc
        k * Y.card ≤ k * A.card := Nat.mul_le_mul_left k hc
        _ = ∑ _u ∈ A, k := by simp [Nat.mul_comm]
        _ ≤ ∑ u ∈ A, (D u).card :=
          sum_le_sum fun u hu => (mem_filter.mp hu).2.le
        _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)
    have h₂ : k * (F.biUnion E).card ≤ 2 * ∑ u ∈ F, (D u).card := by
      refine (Nat.mul_le_mul_left k card_biUnion_le).trans ?_
      rw [mul_sum,mul_sum]
      exact sum_le_sum fun u _ => (hE u).2.1
    have hc' : B.card ≤ S.card + Y.card + (F.biUnion E).card :=
      (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    apply (Nat.mul_le_mul_left k hc').trans
    rw [Nat.mul_add,Nat.mul_add]
    change _ ≤ k * S.card + 3 * ∑ u ∈ F, (D u).card
    omega
  · have small (u : R) (hu : u ∈ F) (v : R) (hv : v ∈ F)
        (he : Agree row B u v) (hne : u ≠ v) : (D u).card ≤ k^2 := by
      by_contra! h
      have hsu : k < (D u).card := lt_of_le_of_lt (Nat.le_self_pow (by decide) _) h
      have hs : Agree row S u v := fun x hx => he x (hSB hx)
      have hsub : E u ⊆ D v := by
        intro x hx
        have hd := (mem_errors row F X S).mp ((hE u).1 hx)
        rw [he x (hEB u hu hx),(agree_iff_trace row).mp hs] at hd
        exact (mem_errors row F X S).mpr hd
      have hsv : k < (D v).card := lt_of_lt_of_le ((hE u).2.2 h) (card_le_card hsub)
      exact hne (hy u (mem_filter.mpr ⟨hu,hsu⟩) v (mem_filter.mpr ⟨hv,hsv⟩)
        (fun x hx => he x (hYB hx)))
    intro u hu v hv he
    by_cases hne : u = v
    · simp [hne,disagree]
    have hs : Agree row S u v := fun x hx => he x (hSB hx)
    apply (card_le_card (error_union row F X hs)).trans
    rw [two_mul]
    exact (card_union_le _ _).trans (Nat.add_le_add (small u hu v hv he hne)
      (small v hv u hu (fun x hx => (he x hx).symm) (Ne.symm hne)))

end KiwiLean.R399.Projection
