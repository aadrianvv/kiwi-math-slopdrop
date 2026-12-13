module

public import KiwiLean.P16a.QuantileManyDensity

/-! Lift a rectangle with product-valued coordinates to a prime witness.
Each distinct coordinate value is charged for its entire prime support. -/
@[expose] public section
namespace KiwiLean.P16a.TransitionMany
open Finset

variable {n s R r a b v : ℕ} {A B : Finset ℕ} {p : ℕ → Fin 2 → ℕ}

private lemma support_size {C : Finset ℕ} {T : Finset ℕ} {q : ℕ → ℕ}
    (ht : ∀ x ∈ C, q x ∈ T) (hq : ∀ x ∈ C, (q x).primeFactors.card ≤ a) :
    ((C.image q).biUnion Nat.primeFactors).card ≤ a*T.card := by
  rw [mul_comm]
  apply le_trans _ (Nat.mul_le_mul_right a (card_le_card (image_subset_iff.mpr ht)))
  apply card_biUnion_le_card_mul
  intro z hz
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hz
  exact hq x hx

theorem witness (hA : A ⊆ Icc 1 n) (hBA : B ⊆ A)
    (ht : ∀ x ∈ B, x = p x 1*p x 0*v ∧ (p x 1).primeFactors.card ≤ a ∧
      (p x 0).primeFactors.card ≤ b ∧ v.primeFactors.card ≤ r)
    (hc : r+a*(R/s+1)+b*s ≤ R)
    (hs : 1 ≤ s) {T : Fin 2 → Finset ℕ}
    (h₀ : (T 0).card = s) (h₁ : (T 1).card = R/s+1)
    (hsub : Fintype.piFinset T ⊆ B.image p) :
    Witness A R := by
  let C := B.filter fun x => p x ∈ Fintype.piFinset T
  have hh : Fintype.piFinset T ⊆ C.image p := by
    intro z hz
    obtain ⟨x,hx,rfl⟩ := mem_image.mp (hsub hz)
    exact mem_image.mpr ⟨x,mem_filter.mpr ⟨hx,hz⟩,rfl⟩
  have hcard : R+1 ≤ C.card := by
    have hu := (card_le_card hh).trans card_image_le
    rw [Fintype.card_piFinset,Fin.prod_univ_two,h₀,h₁] at hu
    exact (Nat.lt_mul_div_succ R hs).trans_le hu
  obtain ⟨z,hz⟩ := card_pos.mp (show 0 < C.card by omega)
  have hCB : C ⊆ B := filter_subset _ _
  let Q (i : Fin 2) := (C.image (fun x => p x i)).biUnion Nat.primeFactors
  have ht' (i : Fin 2) (x) (hx : x ∈ C) : p x i ∈ T i :=
    Fintype.mem_piFinset.mp (mem_filter.mp hx).2 i
  have hq₀ : (Q 0).card ≤ b*s := by
    rw [← h₀]
    exact support_size (ht' 0) fun x hx => (ht x (hCB hx)).2.2.1
  have hq₁ : (Q 1).card ≤ a*(R/s+1) := by
    rw [← h₁]
    exact support_size (ht' 1) fun x hx => (ht x (hCB hx)).2.1
  have hsmall : C.biUnion Nat.primeFactors ⊆ Q 1 ∪ Q 0 ∪ v.primeFactors := by
    refine biUnion_subset.mpr fun x hx => ?_
    have h := (ht x (hCB hx)).1
    have hu : p x 1 * p x 0 * v ≠ 0 := by
      rw [← h]
      exact (show 0 < x from (mem_Icc.mp (hA (hBA (hCB hx)))).1).ne'
    obtain ⟨hp,hv⟩ := mul_ne_zero_iff.mp hu
    obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hp
    rw [h,Nat.primeFactors_mul hp hv,Nat.primeFactors_mul ha hb]
    have hq (i : Fin 2) : (p x i).primeFactors ⊆ Q i := fun _ hz =>
      mem_biUnion.mpr ⟨_,mem_image_of_mem (fun x => p x i) hx,hz⟩
    exact union_subset_union (union_subset_union (hq 1) (hq 0)) Subset.rfl
  obtain ⟨Z,hZ,hz'⟩ := exists_subset_card_eq hcard
  refine witness_iff.mpr ⟨Z,hZ.trans (hCB.trans hBA),hz',?_⟩
  apply le_trans (card_le_card ((biUnion_subset_biUnion_of_subset_left _ hZ).trans hsmall))
  have := card_union_le (Q 1) (Q 0)
  have := card_union_le (Q 1 ∪ Q 0) v.primeFactors
  have := (ht z (hCB hz)).2.2.2
  omega

end KiwiLean.P16a.TransitionMany
