import KiwiLean.P6a.GraphRates
import KiwiLean.P6b.ChamberCover
import KiwiLean.P6b.ColorSlots

/-! Exact volume of a complete multipartite graph. At zero missing
degree the chamber bound is tight: the reverse inequality comes from
ordering the color classes and permuting each of their rank intervals. -/
namespace KiwiLean.P6b.Chamber
open KiwiLean.P6a KiwiLean.P6b.Tail Finset
open scoped Classical
noncomputable section

variable {V I : Type} [LinearOrder I]

@[instance_reducible] private def colorOrder (c : V → I) : PartialOrder V where
  le x y := x = y ∨ c x < c y
  lt x y := c x < c y
  le_refl _ := Or.inl rfl
  le_trans := by
    rintro a b d (rfl | hab) hbd
    · exact hbd
    rcases hbd with rfl | hbd
    · exact Or.inr hab
    · exact Or.inr (hab.trans hbd)
  le_antisymm := by
    rintro a b (rfl | hab) (hba | hba)
    · rfl
    · rfl
    · exact hba.symm
    · exact (hab.not_ge hba.le).elim
  lt_iff_le_not_ge := by
    intro x y
    constructor
    · intro h
      refine ⟨Or.inr h,?_⟩
      rintro (rfl | hyx)
      · exact lt_irrefl _ h
      · exact h.not_ge hyx.le
    · rintro ⟨rfl | h, hn⟩
      · exact (hn (Or.inl rfl)).elim
      · exact h

variable [Fintype I] {m : I → ℕ}

private def blockRank (σ : Sample m) (x : Σ i, Fin (m i)) : ℕ :=
  start m x.1 + (σ x.1 x.2).val

private theorem blockRank_lt (σ : Sample m) {x y : Σ i, Fin (m i)} (h : x.1 < y.1) :
    blockRank σ x < blockRank σ y :=
  (Nat.add_lt_add_left (σ x.1 x.2).isLt _).trans_le
    ((start_sep m h).trans (Nat.le_add_right _ _))

private theorem blockRank_injective (σ : Sample m) : Function.Injective (blockRank σ) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  rcases lt_trichotomy i j with hij | rfl | hij
  · exact ((blockRank_lt σ (x := ⟨i,x⟩) (y := ⟨j,y⟩) hij).ne he).elim
  · have hxy : x = y := (σ i).injective (Fin.ext (Nat.add_left_cancel he))
    rw [hxy]
  · exact ((blockRank_lt σ (x := ⟨j,y⟩) (y := ⟨i,x⟩) hij).ne he.symm).elim

variable [Fintype V] [DecidableEq V]

/-- Every permutation tuple gives a distinct linear extension of the
poset with all classes ordered and no comparisons inside a class. -/
theorem complete_lower (G : SimpleGraph V) (e : (Σ i, Fin (m i)) ≃ V)
    (hG : ∀ i j x y, G.Adj (e ⟨i,x⟩) (e ⟨j,y⟩) ↔ i ≠ j) :
    (∏ i, ((m i).factorial : ℝ)) / (Fintype.card V).factorial ≤ gridVolume G := by
  let c := fun x ↦ (e.symm x).1
  let _ := colorOrder c
  have he : G = compGraph V := by
    ext x y
    change G.Adj x y ↔ c x < c y ∨ c y < c x
    obtain ⟨⟨i,u⟩,rfl⟩ := e.surjective x
    obtain ⟨⟨j,w⟩,rfl⟩ := e.surjective y
    rw [hG]
    simpa only [c,Equiv.symm_apply_apply] using (ne_iff_lt_or_gt (a := i) (b := j))
  rw [he,volume_extensions]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [← Nat.cast_prod,← sample_card,Nat.cast_le]
  let rank := fun (σ : Sample m) ↦ blockRank σ ∘ e.symm
  have hn : (∑ i, m i) = Fintype.card V := by
    simpa only [Fintype.card_sigma,Fintype.card_fin] using Fintype.card_congr e
  rw [← card_univ,extensions]
  refine card_le_card_of_injOn rank ?_ ?_
  · intro σ _
    refine mem_filter.mpr ⟨mem_orders.mpr ⟨?_,?_⟩,
      (blockRank_injective σ).comp e.symm.injective⟩
    · intro x y h
      rcases h with rfl | h
      · exact le_rfl
      · exact (blockRank_lt σ (x := e.symm x) (y := e.symm y) h).le
    · intro x
      have hb := start_total m (e.symm x).1
      rw [hn] at hb
      have hu := (σ (e.symm x).1 (e.symm x).2).isLt
      dsimp only [rank,Function.comp_apply,blockRank]
      omega
  · intro σ _ ρ _ h
    funext i
    apply Equiv.ext
    intro j
    obtain ⟨x,hx⟩ := e.symm.surjective ⟨i,j⟩
    have hh := congrFun h x
    change blockRank σ (e.symm x) = blockRank ρ (e.symm x) at hh
    rw [hx] at hh
    change start m i + (σ i j).val = start m i + (ρ i j).val at hh
    exact Fin.ext (Nat.add_left_cancel hh)

variable [Nonempty I]

theorem complete_slots (G : SimpleGraph V) (e : (Σ i, Fin (m i)) ≃ V)
    (hsize : ∀ i, 0 < m i)
    (hG : ∀ i j x y, G.Adj (e ⟨i,x⟩) (e ⟨j,y⟩) ↔ i ≠ j) :
    gridVolume G = (∏ i, ((m i).factorial : ℝ)) / (Fintype.card V).factorial := by
  apply le_antisymm _ (complete_lower G e hG)
  have miss : Missing G (fun i j ↦ e ⟨i,j⟩) 0 := by
    intro a b hab x
    simp [hG,hab]
  have h := multipartite_bound e miss (J := 0) (L := 1) (ρ := 0)
    (fun i ↦ hsize i) (by decide) (by simp) (by simp) (by norm_num)
  simpa using h

/-- Invariant version in terms of the color function. -/
theorem complete_volume (G : SimpleGraph V) (c : V → I)
    (hsize : ∀ i, 0 < (colorPart c i).card) (hG : ∀ x y, G.Adj x y ↔ c x ≠ c y) :
    gridVolume G = (∏ i, ((colorPart c i).card.factorial : ℝ)) /
      (Fintype.card V).factorial := by
  apply complete_slots G (colorSlots c) hsize
  intro i j x y
  rw [hG,colorSlots_color c i x,colorSlots_color c j y]

#print axioms complete_slots
#print axioms complete_volume
end
end KiwiLean.P6b.Chamber
