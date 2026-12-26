import KiwiLean.S0047.FiniteDoubleLetters

/-! Variant for the wider first row, adapting the marked-band
argument from OpenAI Universal Tensor Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.UniversalTensorSquare.Double
noncomputable section
open scoped TensorProduct
open OAI.Saxl OAI.Saxl.FlagColumns
set_option maxHeartbeats 1800000

def bandLongRowLetter {M b δ : ℕ} (hM : 4 ≤ M) :
    Fin ((ShortColumns.shape b δ).transpose.colLen 0) → Fin ((candidate M b δ).transpose.colLen 0) :=
  bandExtraLetter (le_of_eq (candidateRowAlphabet_size hM).symm)

def bandLongColLetter {M b δ : ℕ} (hM : 4 ≤ M) :
    Fin ((ShortColumns.shape b δ).transpose.colLen 0) → Fin ((candidate M b δ).colLen 0) :=
  bandExtraLetter (le_of_eq (candidateColAlphabet_size hM).symm)

lemma candidateBandRow_extras {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    altWord (fiberGroup (fun i => (candidateBandTableau t
      ((candidateBandSplit hM t s₁ s₂).symm (Sum.inr i))).val.1))
      (rightWord (candidateBandSplit hM t s₁ s₂) (candidateBandRowSeed hM t)) =
      positionProduct (candidateExtraSplit r)
        (letterLift (bandLongRowLetter hM) (polytabloid (transposeTableau s₁)))
        (letterLift (bandShortRowLetter hM) (polytabloid s₂)) := by
  rw [candidateBand_extra_sector hM t s₁ s₂ Prod.fst (Or.inl rfl), altWord_fiber_split,
    candidateBandRow_NE_group, candidateBandRow_SW_group,
    candidateBandRowSeed_NE hM, candidateBandRowSeed_SW hM]
  simp only [polytabloid_eq_altWord, letterLift_altWord]
  rfl

lemma candidateBandCol_extras {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    altWord (fiberGroup (fun i => (candidateBandTableau t
      ((candidateBandSplit hM t s₁ s₂).symm (Sum.inr i))).val.2))
      (rightWord (candidateBandSplit hM t s₁ s₂) (candidateBandColSeed hM t)) =
      positionProduct (candidateExtraSplit r)
        (letterLift (bandShortColLetter hM) (polytabloid s₁))
        (letterLift (bandLongColLetter hM) (polytabloid (transposeTableau s₂))) := by
  rw [candidateBand_extra_sector hM t s₁ s₂ Prod.snd (Or.inr rfl), altWord_fiber_split,
    candidateBandCol_NE_group, candidateBandCol_SW_group,
    candidateBandColSeed_NE hM, candidateBandColSeed_SW hM]
  simp only [polytabloid_eq_altWord, letterLift_altWord]
  rfl

lemma candidateBandRow_factor {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    coordinateProjection (fun w => ∀ i, 2 ≤ (w i).val ↔
      (candidateBandTableau t i).val ∈ attachmentNE M b δ) (candidateBandRow hM t) =
    signC (candidateBandRowShuffle hM t).val •
      positionProduct (candidateBandSplit hM t s₁ s₂) (candidatePathRow hM t s₁ s₂)
        (positionProduct (candidateExtraSplit r)
          (letterLift (bandLongRowLetter hM) (polytabloid (transposeTableau s₁)))
          (letterLift (bandShortRowLetter hM) (polytabloid s₂))) := by
  rw [candidateBandRow_project_extra hM, candidateBandRow_sector_eq hM t s₁ s₂,
    altWord_fiber_split, candidateBandRow_extras hM]
  rfl

lemma candidateBandCol_factor {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    coordinateProjection (fun w => ∀ i, 2 ≤ (w i).val ↔
      (candidateBandTableau t i).val.swap ∈ attachmentNE M b δ) (candidateBandCol hM t) =
    signC (candidateBandColShuffle hM t).val •
      positionProduct (candidateBandSplit hM t s₁ s₂) (candidatePathCol hM t s₁ s₂)
        (positionProduct (candidateExtraSplit r)
          (letterLift (bandShortColLetter hM) (polytabloid s₁))
          (letterLift (bandLongColLetter hM) (polytabloid (transposeTableau s₂)))) := by
  rw [candidateBandCol_project_extra hM, candidateBandCol_sector_eq hM t s₁ s₂,
    altWord_fiber_split, candidateBandCol_extras hM]
  rfl

def candidateExtrasWord {M b δ r : ℕ} (hM : 4 ≤ M)
    (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :=
  positionProduct (candidateExtraSplit r)
    (wordTensor _ _ _
      (letterLift (bandLongRowLetter hM) (polytabloid (transposeTableau s₁)) ⊗ₜ[ℂ]
        letterLift (bandShortColLetter hM) (polytabloid s₁)))
    (wordTensor _ _ _
      (letterLift (bandShortRowLetter hM) (polytabloid s₂) ⊗ₜ[ℂ]
        letterLift (bandLongColLetter hM) (polytabloid (transposeTableau s₂))))

theorem candidateBandPattern_factor {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    coordinateProjection (candidateBandPattern t) (candidateBandWord hM t) =
      (signC (candidateBandRowShuffle hM t).val * signC (candidateBandColShuffle hM t).val) •
        positionProduct (candidateBandSplit hM t s₁ s₂) (candidatePathWord hM t s₁ s₂)
          (candidateExtrasWord hM s₁ s₂) := by
  change coordinateProjection (fun w =>
    (fun v => ∀ i, 2 ≤ (v i).val ↔ (candidateBandTableau t i).val ∈ attachmentNE M b δ)
      (splitLeft w) ∧
    (fun v => ∀ i, 2 ≤ (v i).val ↔ (candidateBandTableau t i).val.swap ∈ attachmentNE M b δ)
      (splitRight w)) _ = _
  rw [candidateBandWord, coordinateProjection_wordTensor
    (fun v => ∀ i, 2 ≤ (v i).val ↔ (candidateBandTableau t i).val ∈ attachmentNE M b δ)
    (fun v => ∀ i, 2 ≤ (v i).val ↔ (candidateBandTableau t i).val.swap ∈ attachmentNE M b δ),
    candidateBandRow_factor hM t s₁ s₂, candidateBandCol_factor hM t s₁ s₂,
    TensorProduct.smul_tmul_smul, map_smul, wordTensor_positionProduct,
    wordTensor_positionProduct]
  rfl

theorem candidateBandWord_separated {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    coordinateProjection
        (wordSector (fun i => ((candidateBandSplit hM t s₁ s₂) i).isLeft = true)
          (candidatePathAlphabet M b δ)) (candidateBandWord hM t) =
      (signC (candidateBandRowShuffle hM t).val * signC (candidateBandColShuffle hM t).val) •
        positionProduct (candidateBandSplit hM t s₁ s₂) (candidatePathWord hM t s₁ s₂)
          (candidateExtrasWord hM s₁ s₂) := by
  classical
  rw [← candidateBandPattern_factor hM t s₁ s₂]
  ext w
  simp only [coordinateProjection_apply]
  by_cases hw : candidateBandWord hM t w = 0
  · simp only [hw, ite_self]
  · rw [candidateBandWord_sector_iff hM t s₁ s₂ w hw]

lemma candidatePathRow_eq {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    candidatePathRow hM t s₁ s₂ =
      letterLift (bandSmallRowLetter hM)
        (relabelWord (candidatePathEquiv hM) (PathLayer.rowAlt (M-1))) := by
  unfold PathLayer.rowAlt
  rw [altWord_relabel, letterLift_altWord]
  unfold candidatePathRow
  congr 1
  · apply Subgroup.ext
    intro g
    change (∀ i, _ = _) ↔ (∀ i, _ = _)
    apply forall_congr'
    intro i
    simp only [candidateBandSplit_path]
    exact candidatePathCell_row_tag hM _ _
  · funext i
    apply Fin.ext
    rw [Function.comp_apply]
    change (candidateBandRowSeed hM t ((candidateBandSplit hM t s₁ s₂).symm (Sum.inl i))).val = _
    rw [candidateBandRowSeed_val, candidateSeparatedRow_path hM _ i
      (candidateBandSplit_path hM t s₁ s₂ i)]
    simp only [bandSmallRowLetter, bandSmallLetter, Fin.val_castLE, Function.comp_apply,
      PathLayer.base, candidatePathEquiv, finCongr_symm, finCongr_apply, Fin.val_cast]
    split_ifs <;> rfl

lemma candidatePathCol_eq {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    candidatePathCol hM t s₁ s₂ =
      letterLift (bandSmallColLetter hM)
        (relabelWord ((Fin.revPerm).trans (candidatePathEquiv hM)) (PathLayer.rowAlt (M-1))) := by
  unfold PathLayer.rowAlt
  rw [altWord_relabel, letterLift_altWord]
  unfold candidatePathCol
  congr 1
  · apply Subgroup.ext
    intro g
    change (∀ i, _ = _) ↔ (∀ i, _ = _)
    apply forall_congr'
    intro i
    simp only [candidateBandSplit_path]
    have hh := candidatePathCell_row_tag (b := b) (δ := δ) hM (g i).rev i.rev
    rw [← candidatePathCell_swap hM, ← candidatePathCell_swap hM] at hh
    simpa only [Prod.fst_swap, Function.comp_apply, PathLayer.tag, Equiv.symm_trans,
      Equiv.trans_apply, candidatePathEquiv, finCongr_symm, finCongr_apply,
      Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_rev, Fin.val_cast,
      show 2*(M-1)+1 = 2*M-1 from by omega] using hh
  · funext i
    apply Fin.ext
    rw [Function.comp_apply]
    change (candidateBandColSeed hM t ((candidateBandSplit hM t s₁ s₂).symm (Sum.inl i))).val = _
    rw [candidateBandColSeed_val, candidateSeparatedRow_path hM _ i.rev (by
      change (candidateBandTableau t _).val.swap = _
      rw [candidateBandSplit_path, candidatePathCell_swap hM])]
    simp only [bandSmallColLetter, bandSmallLetter, Fin.val_castLE, Function.comp_apply,
      PathLayer.base, candidatePathEquiv, Equiv.symm_trans, Equiv.trans_apply,
      finCongr_symm, finCongr_apply, Fin.revPerm_symm, Fin.revPerm_apply, Fin.val_cast, Fin.val_rev,
      show 2*(M-1)+1 = 2*M-1 from by omega]
    split_ifs <;> rfl

theorem candidatePathWord_eq {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    candidatePathWord hM t s₁ s₂ =
      (-1 : ℂ)^(M-1) • letterLift (bandPairSmallLetter hM)
        (relabelWord (candidatePathEquiv hM) (Path.bandWord (M-1))) := by
  rw [candidatePathWord, candidatePathRow_eq hM, candidatePathCol_eq hM,
    ← letterLift_wordTensor, ← map_smul, ← map_smul]
  congr 1
  ext w
  simp only [wordTensor_tmul, relabelWord_apply, Pi.smul_apply, smul_eq_mul]
  have hr : (splitRight w) ∘ (Fin.revPerm.trans (candidatePathEquiv hM)) =
      (fun i => (Path.parts ((w ∘ candidatePathEquiv hM) i)).2) ∘ Fin.rev := rfl
  rw [hr]
  exact PathLayer.paired_rowAlt (M-1) (w ∘ candidatePathEquiv hM)

#print axioms candidatePathWord_eq
end
end OAI.UniversalTensorSquare.Double
