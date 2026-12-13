module

public import KiwiLean.P6a.Containers

/-! Intersecting containers for several edge sizes in the discretized clique polytope. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset Containers

/-- Apply the uniform result simultaneously at the ranks in R. The exponents
add because the family consists of intersections of one container per rank. -/
theorem simultaneous_containers {V : Type*} [DecidableEq V] [Fintype V] {ζ : ℝ}
    (R : Finset ℕ) (hr : ∀ r ∈ R, 1 ≤ r) (hζ : 0 < ζ)
    (H : ℕ → Finset (Finset V)) (h : ∀ r ∈ R, ∀ e ∈ H r, e.card = r) :
    ∃ C : Finset (Finset V),
      C.card ≤ (Fintype.card V + 1)^(∑ r ∈ R, containerExponent (r-1) ζ) ∧
      (∀ B ∈ C, ∀ r ∈ R, ((induced (H r) B).card : ℝ) ≤ ζ * (Fintype.card V : ℝ)^r) ∧
      ∀ I : Finset V, (∀ r ∈ R, Independent (H r) I) → ∃ B ∈ C, I ⊆ B := by
  have monotone (r : ℕ) {A B : Finset V} (hab : A ⊆ B) :
      ((induced (H r) A).card : ℝ) ≤ (induced (H r) B).card := by
    refine Nat.cast_le.mpr (card_le_card fun e he => ?_)
    exact mem_filter.mpr ⟨(mem_filter.mp he).1, (mem_filter.mp he).2.trans hab⟩
  induction R using Finset.induction_on with
  | empty => exact ⟨{univ}, by simp, by simp, fun I _ =>
      ⟨univ, mem_singleton_self _, subset_univ I⟩⟩
  | @insert r R hrR ih =>
    obtain ⟨C, hc, hsp, hco⟩ :=
      dense_containers (hr r (mem_insert_self _ _)) hζ (H r) (h r (mem_insert_self _ _))
    obtain ⟨C', hc', hsp', hco'⟩ := ih
      (fun t ht => hr t (mem_insert_of_mem ht)) (fun t ht => h t (mem_insert_of_mem ht))
    refine ⟨(C ×ˢ C').image (fun p => p.1 ∩ p.2), ?_, ?_, ?_⟩
    · rw [sum_insert hrR, pow_add]
      exact card_image_le.trans (by rw [card_product]; exact Nat.mul_le_mul hc hc')
    · intro B hB t ht
      obtain ⟨⟨U, W⟩, huv, rfl⟩ := mem_image.mp hB
      obtain ⟨hu, hw⟩ := mem_product.mp huv
      rcases mem_insert.mp ht with rfl | ht
      · exact (monotone _ inter_subset_left).trans (hsp U hu)
      · exact (monotone _ inter_subset_right).trans (hsp' W hw _ ht)
    intro I hI
    obtain ⟨U, hu, hiu⟩ := hco I (hI r (mem_insert_self _ _))
    obtain ⟨W, hw, hiw⟩ := hco' I (fun t ht => hI t (mem_insert_of_mem ht))
    exact ⟨U ∩ W, mem_image.mpr ⟨(U, W), mem_product.mpr ⟨hu, hw⟩, rfl⟩,
      subset_inter hiu hiw⟩

end KiwiLean.P6a
