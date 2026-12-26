import KiwiLean.S0047.FiniteEightBand

/-! Variant for the wider first row, adapting the marked-band
argument from OpenAI Universal Tensor Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.UniversalTensorSquare.Double
noncomputable section
open scoped TensorProduct
open OAI.Saxl OAI.Saxl.FlagColumns
set_option maxHeartbeats 1800000

private lemma separatedFirstRowNumber (M b δ j : ℕ) (hM : 4 ≤ M)
    (hj : M-2 ≤ j) (hj' : j < M+b+δ) :
    Equiv.swap (M-1) (M+b-1)
      (if Equiv.swap (M-1) (M+b-1) (Equiv.swap (M+b-1) (M+b+δ-1) j) < M-2 then
        Equiv.swap (M-1) (M+b-1) (Equiv.swap (M+b-1) (M+b+δ-1) j)+2
      else if Equiv.swap (M-1) (M+b-1) (Equiv.swap (M+b-1) (M+b+δ-1) j) < M-2+2 then
        Equiv.swap (M-1) (M+b-1) (Equiv.swap (M+b-1) (M+b+δ-1) j)-(M-2)
      else Equiv.swap (M-1) (M+b-1) (Equiv.swap (M+b-1) (M+b+δ-1) j)) =
      if j = M-2 then 0 else if j = M+b+δ-1 then 1
      else if j = M+b-1 then M+b+δ-1 else j := by
  have hs₀ : Equiv.swap (M-1) (M+b-1) (M-2) = M-2 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  have ht₀ : Equiv.swap (M+b-1) (M+b+δ-1) (M-2) = M-2 :=
    Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  by_cases hj₀ : j = M-2
  · subst j
    rw [ite_eq_left rfl, ht₀, hs₀, ite_eq_right (by omega), ite_eq_left (by omega), Nat.sub_self]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [ite_eq_right hj₀]
  by_cases hj₁ : j = M+b+δ-1
  · subst j
    rw [Equiv.swap_apply_right, Equiv.swap_apply_right, ite_eq_left rfl,
      ite_eq_right (by omega), ite_eq_left (by omega)]
    have he : M-1-(M-2) = 1 := by omega
    rw [he]
    exact Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)
  rw [ite_eq_right hj₁]
  let l := Equiv.swap (M-1) (M+b-1) (Equiv.swap (M+b-1) (M+b+δ-1) j)
  have hl : M-2 ≤ l := by
    dsimp only [l]
    simp only [Equiv.swap_apply_def]
    split_ifs <;> omega
  have hl₀ : l ≠ M-2 := by
    intro he
    have he' := congrArg (fun z => Equiv.swap (M+b-1) (M+b+δ-1) (Equiv.swap (M-1) (M+b-1) z)) he
    simp only [l, Equiv.swap_apply_self, hs₀, ht₀] at he'
    exact hj₀ he'
  have hl₁ : l ≠ M-1 := by
    intro he
    have he' := congrArg (fun z => Equiv.swap (M+b-1) (M+b+δ-1) (Equiv.swap (M-1) (M+b-1) z)) he
    simp only [l, Equiv.swap_apply_self, Equiv.swap_apply_left] at he'
    exact hj₁ he'
  change Equiv.swap (M-1) (M+b-1) (if l < M-2 then l+2 else if l < M-2+2 then l-(M-2) else l) = _
  rw [ite_eq_right (by omega), ite_eq_right (by omega)]
  dsimp only [l]
  rw [Equiv.swap_apply_self]
  by_cases he : j = M+b-1
  · subst j
    rw [Equiv.swap_apply_left, ite_eq_left rfl]
  · rw [Equiv.swap_apply_of_ne_of_ne he hj₁, ite_eq_right he]

lemma candidateSeparatedRow_band (M b δ : ℕ) (hM : 4 ≤ M)
    (x : (candidate M b δ).cells) (hx : M-2 ≤ x.val.1+x.val.2) :
    (candidateSeparatedRow M b δ hM x).val.2 =
      if x.val.1 = 0 then
        if x.val.2 = M-2 then 0 else if x.val.2 = M+b+δ-1 then 1
        else if x.val.2 = M+b-1 then M+b+δ-1 else x.val.2
      else if x.val.2 < M-2-x.val.1+2 then x.val.2-(M-2-x.val.1) else x.val.2 := by
  change (candidateRotateRow M b δ hM (candidateRowShuffle M b δ hM x)).val.2 = _
  rw [candidateRotateRow_col, candidateRowShuffle_row, candidateRowShuffle_col]
  have hm := mem_candidate.mp x.property
  rcases x with ⟨⟨i,j⟩,hm0⟩
  dsimp only at *
  by_cases hi : i = 0
  · subst i
    simp only [ite_true, Nat.sub_zero]
    exact separatedFirstRowNumber M b δ j hM (by omega) (by omega)
  · simp only [hi, ite_false]
    rw [ite_eq_right (show ¬j < M-2-i by omega)]

lemma candidateSeparatedRow_extra {M b δ : ℕ} (hM : 4 ≤ M)
    (x : (candidate M b δ).cells) (hx : M-2 ≤ x.val.1+x.val.2) :
    2 ≤ (candidateSeparatedRow M b δ hM x).val.2 ↔ x.val ∈ attachmentNE M b δ := by
  rw [candidateSeparatedRow_band M b δ hM x hx]
  have hm := mem_candidate.mp x.property
  rcases x with ⟨⟨i,j⟩,hm0⟩
  simp only [mem_attachmentNE]
  dsimp only at *
  split_ifs <;> omega

lemma candidateBandRowSeed_extra {n M b δ : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (i : Fin (candidateBandSize t)) :
    2 ≤ (candidateBandRowSeed hM t i).val ↔
      (candidateBandTableau t i).val ∈ attachmentNE M b δ := by
  rw [candidateBandRowSeed_val]
  exact candidateSeparatedRow_extra hM _ (candidateBandTableau_outside t i)

theorem candidateBandRow_project_extra {n M b δ : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) :
    coordinateProjection (fun w => ∀ i, 2 ≤ (w i).val ↔
      (candidateBandTableau t i).val ∈ attachmentNE M b δ) (candidateBandRow hM t) =
    signC (candidateBandRowShuffle hM t).val •
      altWord (fiberGroup (fun i => (candidateBandTableau t i).val.1) ⊓
        sectorGroup (fun i => (candidateBandTableau t i).val ∈ attachmentNE M b δ))
          (candidateBandRowSeed hM t) := by
  exact altWord_sector_rotated _ _ (fun a => 2 ≤ a.val) _
    (candidateBandRowShuffle hM t) (candidateBandRowSeed_extra hM t)

lemma candidateBandColSeed_extra {n M b δ : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (i : Fin (candidateBandSize t)) :
    2 ≤ (candidateBandColSeed hM t i).val ↔
      (candidateBandTableau t i).val.swap ∈ attachmentNE M b δ := by
  rw [candidateBandColSeed_val]
  apply candidateSeparatedRow_extra hM
  have h := candidateBandTableau_outside t i
  change M-2 ≤ (candidateBandTableau t i).val.2+(candidateBandTableau t i).val.1
  omega

theorem candidateBandCol_project_extra {n M b δ : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) :
    coordinateProjection (fun w => ∀ i, 2 ≤ (w i).val ↔
      (candidateBandTableau t i).val.swap ∈ attachmentNE M b δ) (candidateBandCol hM t) =
    signC (candidateBandColShuffle hM t).val •
      altWord (fiberGroup (fun i => (candidateBandTableau t i).val.2) ⊓
        sectorGroup (fun i => (candidateBandTableau t i).val.swap ∈ attachmentNE M b δ))
          (candidateBandColSeed hM t) := by
  exact altWord_sector_rotated _ _ (fun a => 2 ≤ a.val) _
    (candidateBandColShuffle hM t) (candidateBandColSeed_extra hM t)

lemma candidateSeparatedRow_path {M b δ : ℕ} (hM : 4 ≤ M)
    (x : (candidate M b δ).cells) (q : Fin (2*M-1))
    (hx : x.val = candidatePathCell M b δ q) :
    (candidateSeparatedRow M b δ hM x).val.2 = if q.val = 0 then 0 else (q.val+1)%2 := by
  have hq := q.isLt
  rw [candidateSeparatedRow_band M b δ hM x (by
    rw [hx]; exact (candidatePathCell_mem M b δ hM q).2), hx]
  unfold candidatePathCell
  split_ifs <;> dsimp only at * <;> omega

#print axioms candidateSeparatedRow_path
end
end OAI.UniversalTensorSquare.Double
