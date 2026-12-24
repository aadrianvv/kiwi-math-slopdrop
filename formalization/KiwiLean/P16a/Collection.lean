module

public import KiwiLean.P16a.BicycleMany

/-! A hereditary excess bound. Delete exactly one label after choosing a
minimal bicycle. Any subcollection of the recorded bicycles can later
be lifted, even when the remaining labels overlap. -/
@[expose] public section
namespace KiwiLean.P16a
open Finset Bicycle

variable {E V : Type} [DecidableEq E] [DecidableEq V] {a b : E → V}

/-- Every subcollection pays for at least one unit per bicycle.
This permits thinning after extraction. -/
structure Collection (a b : E → V) (A : Finset E) (C : Finset (Finset E)) (L : ℝ) : Prop where
  sub : ∀ B ∈ C, B ⊆ A
  minimal : ∀ B ∈ C, MinimalBicycle a b B
  size : ∀ B ∈ C, (B.card : ℝ) ≤ L
  surplus : ∀ T ⊆ C, (vertices a b (T.biUnion id)).card + T.card ≤ (T.biUnion id).card

lemma Collection.total {A : Finset E} {C : Finset (Finset E)} {L : ℝ}
    (h : Collection a b A C L) {T : Finset (Finset E)} (ht : T ⊆ C) :
    T.biUnion id ⊆ A ∧ ((T.biUnion id).card : ℝ) ≤ T.card * L := by
  constructor
  · exact biUnion_subset.mpr fun B hb => h.sub B (ht hb)
  · calc
      _ ≤ ((∑ B ∈ T, B.card : ℕ) : ℝ) := Nat.cast_le.mpr card_biUnion_le
      _ = ∑ B ∈ T, (B.card : ℝ) := by simp
      _ ≤ ∑ _B ∈ T, L := sum_le_sum fun B hb => h.size B (ht hb)
      _ = _ := by rw [sum_const,nsmul_eq_mul]

theorem collect_bicycles (a b : E → V) (A : Finset E) {v u : ℕ} (hu : 0 < u)
    (hv : (vertices a b A).card ≤ v) (s : ℕ) (he : v + u + s ≤ A.card + 1) :
    ∃ C : Finset (Finset E), C.card = s ∧
      Collection a b A C (16 * (1 + (v:ℝ)/u) * Real.log (2*v)) := by
  induction s generalizing A with
  | zero =>
    exact ⟨∅,rfl,⟨by simp, by simp, by simp, fun T ht => by
      have := subset_empty.mp ht
      simp [this,vertices]⟩⟩
  | succ s ih =>
    obtain ⟨B,hB,hmin,hsize⟩ := small_bicycle a b A hu hv (by omega)
    obtain ⟨e,heB⟩ := card_pos.mp ((Nat.zero_le _).trans_lt hmin.excess)
    have hea := hB heB
    obtain ⟨C,hcard,hC⟩ := ih (A.erase e)
      ((card_le_card (vertices_mono a b (erase_subset ..))).trans hv)
      (by rw [card_erase_of_mem hea]; omega)
    have hn : B ∉ C := fun h => notMem_erase _ _ (hC.sub B h heB)
    refine ⟨insert B C, by rw [card_insert_of_notMem hn, hcard], ?_⟩
    constructor
    · intro D hd; rcases mem_insert.mp hd with rfl|h
      · exact hB
      · exact (hC.sub D h).trans (erase_subset ..)
    · intro D hd; rcases mem_insert.mp hd with rfl|h
      · exact hmin
      · exact hC.minimal D h
    · intro D hd; rcases mem_insert.mp hd with rfl|h
      · exact hsize
      · exact hC.size D h
    intro T ht
    by_cases h : B ∈ T
    · have hsub : T.erase B ⊆ C := by
        intro D hd
        exact (mem_insert.mp (ht (mem_erase.mp hd).2)).resolve_left (mem_erase.mp hd).1
      have hgain := hmin.gain (T := (T.erase B).biUnion id) heB (by
        intro hh
        obtain ⟨D,hd,heD⟩ := mem_biUnion.mp hh
        exact notMem_erase _ _ (hC.sub D (hsub hd) heD))
      have ht' := hC.surplus _ hsub
      rw [← insert_erase h,biUnion_insert,card_insert_of_notMem (notMem_erase _ _),id_eq]
      omega
    · exact hC.surplus T fun D hd => (mem_insert.mp (ht hd)).resolve_left
        (fun hd' => h (hd' ▸ hd))

end KiwiLean.P16a
