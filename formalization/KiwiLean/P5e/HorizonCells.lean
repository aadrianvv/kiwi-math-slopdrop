import KiwiLean.P5e.HorizonMesh

/-! Any monotone list whose neighboring observation times are separated
by more than a mesh width gives a simultaneous closed-cell witness. The
right endpoint of the whole path is assigned to the final cell. -/
namespace KiwiLean.P5e.Bonus
open KiwiLean.P5d Finset
noncomputable section

private theorem locate {N : ℕ} (hN : 0 < N) (u : ↥unitInterval) :
    ∃ j < N, u ∈ cell N j := by
  let y := (N:ℝ) * (u:ℝ)
  let j := min ⌊y⌋₊ (N-1)
  have hy : 0 ≤ y := mul_nonneg (Nat.cast_nonneg _) u.property.1
  have hn : y ≤ N := mul_le_of_le_one_right (Nat.cast_nonneg _) u.property.2
  refine ⟨j,(min_le_right _ _).trans_lt (by omega),
    (Nat.cast_le.mpr (min_le_left _ _)).trans (Nat.floor_le hy),?_⟩
  change y ≤ (j:ℝ)+1
  rcases le_total ⌊y⌋₊ (N-1) with h|h
  · rw [show j = ⌊y⌋₊ from min_eq_left h]
    exact (Nat.lt_floor_add_one _).le
  · rw [show j = N-1 from min_eq_right h,Nat.cast_sub hN,Nat.cast_one,sub_add_cancel]
    exact hn

theorem spaced_count {N m : ℕ} (hN : 0 < N) (w : WalkPath 2) (u : ℕ → ↥unitInterval)
    (hu : ∀ i j, i < j → j < m → u i ≤ u j ∧ 1/(N:ℝ) < dist (u i) (u j) ∧
      w (u i) ≤ w (u j)) : m ≤ P5d.count N w := by
  choose c hc hcell using fun i ↦ locate hN (u i)
  have ho {i j : ℕ} (hij : i < j) (hj : j < m) : c i < c j := by
    obtain ⟨hle,hd,_⟩ := hu i j hij hj
    change 1/(N:ℝ) < dist (u i:ℝ) (u j:ℝ) at hd
    rw [Real.dist_eq,abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr (show
      (u i:ℝ) ≤ (u j:ℝ) from hle)),div_lt_iff₀ (by positivity)] at hd
    by_contra! hh
    have hh' : (c j:ℝ) ≤ c i := by exact_mod_cast hh
    linarith only [hd,hh',(hcell i).1,(hcell j).2]
  have hi : Set.InjOn c (↑(range m) : Set ℕ) := by
    intro i hi j hj he
    rcases lt_trichotomy i j with h|h|h
    · exact ((ho h (mem_range.mp hj)).ne he).elim
    · exact h
    · exact ((ho h (mem_range.mp hi)).ne he.symm).elim
  have hs : (range m).image c ⊆ range N := by
    intro a ha
    obtain ⟨i,_,rfl⟩ := mem_image.mp ha
    exact mem_range.mpr (hc i)
  refine le_trans (le_of_eq ((card_range m).symm.trans (card_image_of_injOn hi).symm))
    (le_optimum (P := Hits N w) hs ?_)
  choose! v hv he using fun a (ha : a ∈ (range m).image c) ↦ mem_image.mp ha
  refine ⟨fun a ↦ u (v a),fun a ha ↦ ?_,fun a ha b hb hab ↦ ?_⟩
  · simpa only [he a ha] using hcell (v a)
  · have hh : c (v a) < c (v b) := by rwa [he a ha,he b hb]
    have hlt : v a < v b := by
      by_contra! h
      rcases h.eq_or_lt with h|h
      · rw [h] at hh
        exact lt_irrefl _ hh
      · exact hh.not_ge (ho h (mem_range.mp (hv a ha))).le
    exact (hu _ _ hlt (mem_range.mp (hv b hb))).2.2

#print axioms spaced_count
end
end KiwiLean.P5e.Bonus
