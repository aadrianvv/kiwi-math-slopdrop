import KiwiLean.S0047.EnlargedAdjPortNeighbor
import OAI.RepresentationTheory.UniversalSquare.Specht.ColumnReorder
/-! Scoped Lean 4.35 port of Band/OddStrip and Band/TwoPathGeometry from OpenAI's Universal Tensor Squares.
https://github.com/openai/math/tree/adc7f1241b42e322a6451854ab7e4b4c146bf78a/lean/OAI/RepresentationTheory/UniversalSquare .
Apache-2.0; see formalization/optional/s0047-split-square/LICENSE-openai-math.
Global imports are replaced with the exact dependencies of these declarations. -/
namespace OAI.Saxl.Balance
noncomputable section
open scoped TensorProduct

lemma card_of_height_two (μ : YoungDiagram) (hμ : μ.colLen 0 ≤ 2) :
    μ.card = μ.rowLen 0 + μ.rowLen 1 := by
  rw [← rowPrefix_eq_card μ hμ]
  simp [rowPrefix, Finset.sum_range_succ]

lemma short_rowLen (b δ i : ℕ) :
    (ShortColumns.shape b δ).rowLen i = if i = 0 then b+δ else if i = 1 then b else 0 := by
  apply eq_of_forall_lt_iff
  intro j
  rw [← YoungDiagram.mem_iff_lt_rowLen, ShortColumns.mem_shape]
  split_ifs <;> simp_all

lemma short_card (b δ : ℕ) :
    (ShortColumns.shape b δ).card = 2*b+δ := by
  rw [card_of_height_two _ (ShortColumns.height_le b δ)]
  simp [short_rowLen]
  omega


def appendShortMap (p r q : ℕ) (hq : p+r=q) :
    (ShortColumns.shape p 1).cells ⊕ (ShortColumns.shape r 1).cells →
      (ShortColumns.shape q 2).cells :=
  Sum.elim
    (fun c => ⟨(c.val.1, if c.val.2 = p then q else c.val.2), by
      have hc := (ShortColumns.mem_shape p 1 c.val.1 c.val.2).mp c.property
      apply (ShortColumns.mem_shape q 2 _ _).mpr
      split_ifs <;> omega⟩)
    (fun c => ⟨(c.val.1, if c.val.2 = r then q+1 else p+c.val.2), by
      have hc := (ShortColumns.mem_shape r 1 c.val.1 c.val.2).mp c.property
      apply (ShortColumns.mem_shape q 2 _ _).mpr
      split_ifs <;> omega⟩)

lemma appendShortMap_injective (p r q : ℕ) (hq : p+r=q) :
    Function.Injective (appendShortMap p r q hq) := by
  intro x y he
  have hh := congrArg Subtype.val he
  cases x with
  | inl x =>
    have hx := (ShortColumns.mem_shape p 1 x.val.1 x.val.2).mp x.property
    cases y with
    | inl y =>
      have hy := (ShortColumns.mem_shape p 1 y.val.1 y.val.2).mp y.property
      apply congrArg Sum.inl
      apply Subtype.ext
      apply Prod.ext
      · simpa only [appendShortMap, Sum.elim_inl, Sum.elim_inr] using congrArg Prod.fst hh
      · have ht := congrArg Prod.snd hh
        change (if x.val.2 = p then q else x.val.2) =
          (if y.val.2 = p then q else y.val.2) at ht
        split_ifs at ht <;> omega
    | inr y =>
      have hy := (ShortColumns.mem_shape r 1 y.val.1 y.val.2).mp y.property
      have ht := congrArg Prod.snd hh
      change (if x.val.2 = p then q else x.val.2) =
        (if y.val.2 = r then q+1 else p+y.val.2) at ht
      split_ifs at ht <;> omega
  | inr x =>
    have hx := (ShortColumns.mem_shape r 1 x.val.1 x.val.2).mp x.property
    cases y with
    | inl y =>
      have hy := (ShortColumns.mem_shape p 1 y.val.1 y.val.2).mp y.property
      have ht := congrArg Prod.snd hh
      change (if x.val.2 = r then q+1 else p+x.val.2) =
        (if y.val.2 = p then q else y.val.2) at ht
      split_ifs at ht <;> omega
    | inr y =>
      have hy := (ShortColumns.mem_shape r 1 y.val.1 y.val.2).mp y.property
      apply congrArg Sum.inr
      apply Subtype.ext
      apply Prod.ext
      · simpa only [appendShortMap, Sum.elim_inl, Sum.elim_inr] using congrArg Prod.fst hh
      · have ht := congrArg Prod.snd hh
        change (if x.val.2 = r then q+1 else p+x.val.2) =
          (if y.val.2 = r then q+1 else p+y.val.2) at ht
        split_ifs at ht <;> omega

def appendShortCells (p r q : ℕ) (hq : p+r=q) :
    (ShortColumns.shape p 1).cells ⊕ (ShortColumns.shape r 1).cells ≃
      (ShortColumns.shape q 2).cells :=
  Equiv.ofBijective (appendShortMap p r q hq)
    ((Fintype.bijective_iff_injective_and_card _).mpr
      ⟨appendShortMap_injective p r q hq, by
        rw [Fintype.card_sum, Fintype.card_coe, Fintype.card_coe, Fintype.card_coe]
        change (ShortColumns.shape p 1).card + (ShortColumns.shape r 1).card =
          (ShortColumns.shape q 2).card
        rw [short_card, short_card, short_card]
        omega⟩)

@[simp] lemma appendShortCells_left (p r q : ℕ) (hq : p+r=q)
    (c : (ShortColumns.shape p 1).cells) :
    (appendShortCells p r q hq (Sum.inl c)).val =
      (c.val.1, if c.val.2 = p then q else c.val.2) := rfl

@[simp] lemma appendShortCells_right (p r q : ℕ) (hq : p+r=q)
    (c : (ShortColumns.shape r 1).cells) :
    (appendShortCells p r q hq (Sum.inr c)).val =
      (c.val.1, if c.val.2 = r then q+1 else p+c.val.2) := rfl

lemma appendShortCells_column_same (p r q : ℕ) (hq : p+r=q)
    (x y : (ShortColumns.shape p 1).cells ⊕ (ShortColumns.shape r 1).cells)
    (h : (appendShortCells p r q hq x).val.2 =
      (appendShortCells p r q hq y).val.2) : x.isLeft = y.isLeft := by
  cases x with
  | inl x =>
    cases y with
    | inl y => rfl
    | inr y =>
      have hx := (ShortColumns.mem_shape p 1 x.val.1 x.val.2).mp x.property
      have hy := (ShortColumns.mem_shape r 1 y.val.1 y.val.2).mp y.property
      simp only [appendShortCells_left, appendShortCells_right] at h
      split_ifs at h <;> omega
  | inr x =>
    cases y with
    | inr y => rfl
    | inl y =>
      have hx := (ShortColumns.mem_shape r 1 x.val.1 x.val.2).mp x.property
      have hy := (ShortColumns.mem_shape p 1 y.val.1 y.val.2).mp y.property
      simp only [appendShortCells_left, appendShortCells_right] at h
      split_ifs at h <;> omega

lemma appendShortCells_left_col (p r q : ℕ) (hq : p+r=q)
    (x y : (ShortColumns.shape p 1).cells) :
    (appendShortCells p r q hq (Sum.inl x)).val.2 =
      (appendShortCells p r q hq (Sum.inl y)).val.2 ↔ x.val.2 = y.val.2 := by
  have hx := (ShortColumns.mem_shape p 1 x.val.1 x.val.2).mp x.property
  have hy := (ShortColumns.mem_shape p 1 y.val.1 y.val.2).mp y.property
  simp only [appendShortCells_left]
  split_ifs <;> omega

lemma appendShortCells_right_col (p r q : ℕ) (hq : p+r=q)
    (x y : (ShortColumns.shape r 1).cells) :
    (appendShortCells p r q hq (Sum.inr x)).val.2 =
      (appendShortCells p r q hq (Sum.inr y)).val.2 ↔ x.val.2 = y.val.2 := by
  have hx := (ShortColumns.mem_shape r 1 x.val.1 x.val.2).mp x.property
  have hy := (ShortColumns.mem_shape r 1 y.val.1 y.val.2).mp y.property
  simp only [appendShortCells_right]
  split_ifs <;> omega

def appendShortTableau {n a b : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin a ⊕ Fin b)
    (s : Tableau a (ShortColumns.shape p 1))
    (t : Tableau b (ShortColumns.shape r 1)) : Tableau n (ShortColumns.shape q 2) :=
  e.trans ((s.sumCongr t).trans (appendShortCells p r q hq))

lemma appendShort_polytabloid {n a b : ℕ} (p r q : ℕ) (hq : p+r=q)
    (e : Fin n ≃ Fin a ⊕ Fin b)
    (s : Tableau a (ShortColumns.shape p 1))
    (t : Tableau b (ShortColumns.shape r 1)) :
    letterLift (Fin.castLE (ShortColumns.height_le q 2))
      (polytabloid (appendShortTableau p r q hq e s t)) =
      positionProduct e
        (letterLift (Fin.castLE (ShortColumns.height_le p 1)) (polytabloid s))
        (letterLift (Fin.castLE (ShortColumns.height_le r 1)) (polytabloid t)) := by
  let T := appendShortTableau p r q hq e s t
  let f := fun i => (T i).val.2
  have hs (i : Fin a) : T (e.symm (Sum.inl i)) =
      appendShortCells p r q hq (Sum.inl (s i)) := by simp [T, appendShortTableau]
  have ht (i : Fin b) : T (e.symm (Sum.inr i)) =
      appendShortCells p r q hq (Sum.inr (t i)) := by simp [T, appendShortTableau]
  have hf : fiberGroup f = fiberGroup f ⊓ sectorGroup (fun i => (e i).isLeft = true) := by
    apply le_antisymm
    · intro g hg
      refine ⟨hg, ?_⟩
      intro i
      have hh := appendShortCells_column_same p r q hq
        ((s.sumCongr t) (e (g i))) ((s.sumCongr t) (e i)) (hg i)
      have he (i : Fin n) : ((s.sumCongr t) (e i)).isLeft = (e i).isLeft := by
        cases e i <;> rfl
      rw [he, he] at hh
      change (e (g i)).isLeft = true ↔ (e i).isLeft = true
      rw [hh]
    · exact inf_le_left
  have hl : fiberGroup (fun i => f (e.symm (Sum.inl i))) = columnGroup s := by
    apply Subgroup.ext
    intro g
    change (∀ i, (T (e.symm (Sum.inl (g i)))).val.2 =
      (T (e.symm (Sum.inl i))).val.2) ↔ (∀ i, (s (g i)).val.2 = (s i).val.2)
    simp only [hs, appendShortCells_left_col]
  have hr : fiberGroup (fun i => f (e.symm (Sum.inr i))) = columnGroup t := by
    apply Subgroup.ext
    intro g
    change (∀ i, (T (e.symm (Sum.inr (g i)))).val.2 =
      (T (e.symm (Sum.inr i))).val.2) ↔ (∀ i, (t (g i)).val.2 = (t i).val.2)
    simp only [ht, appendShortCells_right_col]
  rw [polytabloid_eq_altWord, letterLift_altWord]
  change altWord (fiberGroup f) _ = _
  rw [hf, altWord_fiber_split, hl, hr,
    polytabloid_eq_altWord, polytabloid_eq_altWord, letterLift_altWord, letterLift_altWord]
  congr 2
  · funext i
    apply Fin.ext
    change (T (e.symm (Sum.inl i))).val.1 = (s i).val.1
    rw [hs]
    rfl
  · funext i
    apply Fin.ext
    change (T (e.symm (Sum.inr i))).val.1 = (t i).val.1
    rw [ht]
    rfl

end
end OAI.Saxl.Balance

