import KiwiLean.S0047.EnlargedGapPortCells
/-! Scoped Lean 4.35 port of Band/TwoPathGeometry from OpenAI's Universal Tensor Squares.
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Global imports are replaced with the exact dependencies of these declarations. -/
namespace OAI.Saxl.Balance
noncomputable section
open scoped TensorProduct

def twoPathLeft {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) :
    Tableau n (ShortColumns.shape q 2) :=
  appendShortTableau p r q hq e (neighborLayer p) (neighborLayer r)

def twoPathRight {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) :
    Tableau n (ShortColumns.shape q 2) :=
  appendShortTableau r p q (by omega) (e.trans (Equiv.sumComm _ _))
    (Fin.revPerm.trans (neighborLayer r)) (Fin.revPerm.trans (neighborLayer p))

lemma appendShortCells_left_neighbor (p r q : ℕ) (hq : p+r=q)
    (i : Fin (2*p+1)) :
    (appendShortCells p r q hq (Sum.inl (neighborLayer p i))).val.2 =
      if i.val = 0 then q else p-1-(i.val-1)/2 := by
  rw [appendShortCells_left, neighborLayer_col]
  have hi := i.isLt
  split_ifs <;> omega

lemma appendShortCells_right_neighbor (p r q : ℕ) (hq : p+r=q)
    (i : Fin (2*r+1)) :
    (appendShortCells p r q hq (Sum.inr (neighborLayer r i))).val.2 =
      if i.val = 0 then q+1 else p+(r-1-(i.val-1)/2) := by
  rw [appendShortCells_right, neighborLayer_col]
  have hi := i.isLt
  split_ifs <;> omega

lemma twoPathLeft_col_left {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) (i : Fin (2*p+1)) :
    (twoPathLeft p r q hq e (e.symm (Sum.inl i))).val.2 =
      if i.val = 0 then q else p-1-(i.val-1)/2 := by
  simp only [twoPathLeft, appendShortTableau, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inl]
  exact appendShortCells_left_neighbor p r q hq i

lemma twoPathLeft_col_right {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) (i : Fin (2*r+1)) :
    (twoPathLeft p r q hq e (e.symm (Sum.inr i))).val.2 =
      if i.val = 0 then q+1 else p+(r-1-(i.val-1)/2) := by
  simp only [twoPathLeft, appendShortTableau, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.sumCongr_apply, Sum.map_inr]
  exact appendShortCells_right_neighbor p r q hq i

lemma twoPathRight_col_left {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) (i : Fin (2*p+1)) :
    (twoPathRight p r q hq e (e.symm (Sum.inl i))).val.2 =
      if i.rev.val = 0 then q+1 else r+(p-1-(i.rev.val-1)/2) := by
  simp only [twoPathRight, appendShortTableau, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.sumComm_apply, Sum.swap_inl,
    Equiv.sumCongr_apply, Sum.map_inr]
  exact appendShortCells_right_neighbor r p q (by omega) i.rev

lemma twoPathRight_col_right {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) (i : Fin (2*r+1)) :
    (twoPathRight p r q hq e (e.symm (Sum.inr i))).val.2 =
      if i.rev.val = 0 then q else r-1-(i.rev.val-1)/2 := by
  simp only [twoPathRight, appendShortTableau, Equiv.trans_apply,
    Equiv.apply_symm_apply, Equiv.sumComm_apply, Sum.swap_inr,
    Equiv.sumCongr_apply, Sum.map_inl]
  exact appendShortCells_left_neighbor r p q (by omega) i.rev

theorem twoPath_outputs {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) :
    inOutputs (Set.Icc q (2*q+3))
      (mergeWords (rowWord (transposeTableau (twoPathLeft p r q hq e)))
        (rowWord (transposeTableau (twoPathRight p r q hq e)))) := by
  intro i
  simp only [output, mergeWords, Equiv.symm_apply_apply]
  change (twoPathLeft p r q hq e i).val.2 +
    (twoPathRight p r q hq e i).val.2 + 1 ∈ Set.Icc q (2*q+3)
  obtain ⟨j,rfl⟩ := e.symm.surjective i
  cases j with
  | inl j =>
    rw [twoPathLeft_col_left, twoPathRight_col_left]
    simp only [Set.mem_Icc, Fin.val_rev]
    have hj := j.isLt
    split_ifs <;> omega
  | inr j =>
    rw [twoPathLeft_col_right, twoPathRight_col_right]
    simp only [Set.mem_Icc, Fin.val_rev]
    have hj := j.isLt
    split_ifs <;> omega

lemma positionProduct_swap {n a b d : ℕ} (e : Fin n ≃ Fin a ⊕ Fin b)
    (x : WordSpace a d) (y : WordSpace b d) :
    positionProduct (e.trans (Equiv.sumComm _ _)) y x = positionProduct e x y := by
  funext w
  exact mul_comm _ _

lemma neighborLayer_reverse_word (r : ℕ) :
    letterLift (Fin.castLE (ShortColumns.height_le r 1))
      (polytabloid (Fin.revPerm.trans (neighborLayer r))) =
        wordRep (2*r+1) 2 Fin.revPerm (PathLayer.rowAlt r) := by
  rw [polytabloid_move (neighborLayer r) (Fin.revPerm.trans (neighborLayer r))]
  have he : tableauMove (neighborLayer r) (Fin.revPerm.trans (neighborLayer r)) =
      Fin.revPerm := by
    apply Equiv.ext
    intro i
    simp only [tableauMove, Equiv.trans_apply, Equiv.symm_trans_apply,
      Equiv.symm_apply_apply]
    rfl
  rw [he, Representation.IntertwiningMap.isIntertwining, neighborLayer_polytabloid]

lemma twoPathLeft_word {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) :
    letterLift (Fin.castLE (ShortColumns.height_le q 2))
      (polytabloid (twoPathLeft p r q hq e)) =
        positionProduct e (PathLayer.rowAlt p) (PathLayer.rowAlt r) := by
  rw [twoPathLeft, appendShort_polytabloid,
    neighborLayer_polytabloid, neighborLayer_polytabloid]

lemma twoPathRight_word {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) :
    letterLift (Fin.castLE (ShortColumns.height_le q 2))
      (polytabloid (twoPathRight p r q hq e)) =
        positionProduct e (wordRep (2*p+1) 2 Fin.revPerm (PathLayer.rowAlt p))
          (wordRep (2*r+1) 2 Fin.revPerm (PathLayer.rowAlt r)) := by
  rw [twoPathRight, appendShort_polytabloid,
    neighborLayer_reverse_word, neighborLayer_reverse_word, positionProduct_swap]

def twoPathLetter (q : ℕ) :
    Fin ((ShortColumns.shape q 2).transpose.transpose.colLen 0) → Fin 2 :=
  (Fin.castLE (ShortColumns.height_le q 2)) ∘ Fin.cast
    (congrArg (fun ν : YoungDiagram => ν.colLen 0)
      (YoungDiagram.transpose_transpose (ShortColumns.shape q 2)))

lemma twoPath_doubleTranspose_word {n : ℕ} (q : ℕ)
    (t : Tableau n (ShortColumns.shape q 2)) :
    letterLift (twoPathLetter q) (polytabloid (transposeTableau (transposeTableau t))) =
      letterLift (Fin.castLE (ShortColumns.height_le q 2)) (polytabloid t) := by
  rw [twoPathLetter, letterLift_comp]
  change letterLift _ (letterLift _ (polytabloid (transposeTableau (transposeTableau t)))) = _
  rw [polytabloid_doubleTranspose]

lemma twoPath_pair_word {n : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin (2*p+1) ⊕ Fin (2*r+1)) :
    pairWordMap (letterLift (twoPathLetter q)) (letterLift (twoPathLetter q))
      (wordTensor _ _ _
        (polytabloid (transposeTableau (transposeTableau (twoPathLeft p r q hq e))) ⊗ₜ[ℂ]
          polytabloid (transposeTableau (transposeTableau (twoPathRight p r q hq e))))) =
      (-1 : ℂ)^q • positionProduct e (Path.bandWord p) (Path.bandWord r) := by
  rw [pairWordMap_tensor, twoPath_doubleTranspose_word, twoPath_doubleTranspose_word,
    twoPathLeft_word, twoPathRight_word]
  funext w
  rw [wordTensor_tmul]
  change (PathLayer.rowAlt p (leftWord e (splitLeft w)) *
      PathLayer.rowAlt r (rightWord e (splitLeft w))) *
    (PathLayer.rowAlt p (leftWord e (splitRight w) ∘ Fin.rev) *
      PathLayer.rowAlt r (rightWord e (splitRight w) ∘ Fin.rev)) =
    (-1 : ℂ)^q * (Path.bandWord p (leftWord e w) * Path.bandWord r (rightWord e w))
  have hp := PathLayer.paired_rowAlt p (leftWord e w)
  have hr := PathLayer.paired_rowAlt r (rightWord e w)
  change PathLayer.rowAlt p (leftWord e (splitLeft w)) *
    PathLayer.rowAlt p (leftWord e (splitRight w) ∘ Fin.rev) = _ at hp
  change PathLayer.rowAlt r (rightWord e (splitLeft w)) *
    PathLayer.rowAlt r (rightWord e (splitRight w) ∘ Fin.rev) = _ at hr
  calc
    _ = (PathLayer.rowAlt p (leftWord e (splitLeft w)) *
        PathLayer.rowAlt p (leftWord e (splitRight w) ∘ Fin.rev)) *
      (PathLayer.rowAlt r (rightWord e (splitLeft w)) *
        PathLayer.rowAlt r (rightWord e (splitRight w) ∘ Fin.rev)) := by ring
    _ = _ := by rw [hp, hr, ← hq, pow_add]; ring

end
end OAI.Saxl.Balance

