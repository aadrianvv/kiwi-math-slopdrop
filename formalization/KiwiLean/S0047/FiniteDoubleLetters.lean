import KiwiLean.S0047.FiniteDoubleShuffle

/-! Variant for the wider first row, adapting the marked-band
argument from OpenAI Universal Tensor Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.UniversalTensorSquare.Double
noncomputable section
open scoped TensorProduct
open OAI.Saxl OAI.Saxl.FlagColumns
set_option maxHeartbeats 1800000

lemma candidateSeparatedRow_NE {M b δ : ℕ} (hM : 4 ≤ M)
    (x : (candidate M b δ).cells) (z : (ShortColumns.shape b δ).cells)
    (hx : x.val = candidateNECell M z) :
    (candidateSeparatedRow M b δ hM x).val.2 =
      if 0 < M ∧ z.val.2 = b then M+b+δ-1 else M-1+z.val.2 := by
  classical
  have hz := (ShortColumns.mem_shape b δ z.val.1 z.val.2).mp z.property
  rw [candidateSeparatedRow_band M b δ hM x (by rw [hx]; dsimp [candidateNECell]; omega), hx]
  dsimp +instances only [candidateNECell]
  split_ifs <;> omega

lemma candidateSeparatedRow_SW {M b δ : ℕ} (hM : 4 ≤ M)
    (x : (candidate M b δ).cells) (z : (ShortColumns.shape b δ).cells)
    (hx : x.val = (candidateNECell M z).swap) :
    (candidateSeparatedRow M b δ hM x).val.2 = z.val.1 := by
  classical
  have hz := (ShortColumns.mem_shape b δ z.val.1 z.val.2).mp z.property
  rw [candidateSeparatedRow_band M b δ hM x (by rw [hx]; dsimp [candidateNECell]; omega), hx]
  dsimp +instances only [candidateNECell, Prod.swap]
  split_ifs <;> omega

def bandExtraLetter {M b δ D : ℕ} (hD : M+b+δ ≤ D) :
    Fin ((ShortColumns.shape b δ).transpose.colLen 0) → Fin D :=
  fun c => ⟨if 0 < M ∧ c.val = b then M+b+δ-1 else M-1+c.val, by
    have hc := c.isLt
    have hc' : c.val < b+δ := by simpa only [shortColumns_width] using hc
    split_ifs <;> omega⟩

lemma bandExtraLetter_injective {M b δ D : ℕ} (hD : M+b+δ ≤ D) :
    Function.Injective (@bandExtraLetter M b δ D hD) := by
  intro i j he
  have hv := congrArg Fin.val he
  apply Fin.ext
  have hi : i.val < b+δ := by simpa only [shortColumns_width] using i.isLt
  have hj : j.val < b+δ := by simpa only [shortColumns_width] using j.isLt
  dsimp only [bandExtraLetter] at hv
  split_ifs at hv <;> omega

lemma bandExtraLetter_high {M b δ D : ℕ} (hM : 4 ≤ M) (hD : M+b+δ ≤ D)
    (c : Fin ((ShortColumns.shape b δ).transpose.colLen 0)) :
    2 ≤ (bandExtraLetter hD c).val := by
  have hi : c.val < b+δ := by simpa only [shortColumns_width] using c.isLt
  dsimp only [bandExtraLetter]
  split_ifs <;> omega

lemma candidateBandRowSeed_NE {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    leftWord (candidateExtraSplit r)
      (rightWord (candidateBandSplit hM t s₁ s₂) (candidateBandRowSeed hM t)) =
      bandExtraLetter (le_of_eq (candidateRowAlphabet_size hM).symm) ∘
        rowWord (transposeTableau s₁) := by
  funext i
  apply Fin.ext
  rw [leftWord, rightWord, candidateBandRowSeed_val]
  exact candidateSeparatedRow_NE hM _ (s₁ i) (candidateBandSplit_NE hM t s₁ s₂ i)

lemma candidateBandRowSeed_SW {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    rightWord (candidateExtraSplit r)
      (rightWord (candidateBandSplit hM t s₁ s₂) (candidateBandRowSeed hM t)) =
      Fin.castLE (show (ShortColumns.shape b δ).colLen 0 ≤
        (candidate M b δ).transpose.colLen 0 from
        (ShortColumns.height_le b δ).trans (by rw [candidateRowAlphabet_size hM]; omega)) ∘
          rowWord s₂ := by
  funext i
  apply Fin.ext
  rw [rightWord, rightWord, candidateBandRowSeed_val]
  exact candidateSeparatedRow_SW hM _ (s₂ i) (candidateBandSplit_SW hM t s₁ s₂ i)

lemma candidateBandColSeed_NE {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    leftWord (candidateExtraSplit r)
      (rightWord (candidateBandSplit hM t s₁ s₂) (candidateBandColSeed hM t)) =
      Fin.castLE (show (ShortColumns.shape b δ).colLen 0 ≤
        (candidate M b δ).colLen 0 from
        (ShortColumns.height_le b δ).trans (by rw [candidateColAlphabet_size hM]; omega)) ∘
          rowWord s₁ := by
  funext i
  apply Fin.ext
  rw [leftWord, rightWord, candidateBandColSeed_val]
  apply candidateSeparatedRow_SW hM _ (s₁ i)
  change (candidateBandTableau t _).val.swap = _
  rw [candidateBandSplit_NE]

lemma candidateBandColSeed_SW {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    rightWord (candidateExtraSplit r)
      (rightWord (candidateBandSplit hM t s₁ s₂) (candidateBandColSeed hM t)) =
      bandExtraLetter (le_of_eq (candidateColAlphabet_size hM).symm) ∘
        rowWord (transposeTableau s₂) := by
  funext i
  apply Fin.ext
  rw [rightWord, rightWord, candidateBandColSeed_val]
  apply candidateSeparatedRow_NE hM _ (s₂ i)
  change (candidateBandTableau t _).val.swap = _
  rw [candidateBandSplit_SW, Prod.swap_swap]

#print axioms candidateBandColSeed_SW
end
end OAI.UniversalTensorSquare.Double
