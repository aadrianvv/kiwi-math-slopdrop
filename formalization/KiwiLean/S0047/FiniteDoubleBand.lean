import KiwiLean.S0047.FiniteDoubleFactor
import KiwiLean.S0047.FiniteDoubleExtras

/-! Variant for the wider first row, adapting the marked-band
argument from OpenAI Universal Tensor Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.UniversalTensorSquare.Double
noncomputable section
open scoped TensorProduct
open OAI.Saxl OAI.Saxl.FlagColumns
set_option maxHeartbeats 1800000

def bandNELetter {M b δ : ℕ} (hM : 4 ≤ M) :=
  pairLetterMap (bandLongRowLetter (b := b) (δ := δ) hM) (bandShortColLetter (b := b) (δ := δ) hM)

def bandSWLetter {M b δ : ℕ} (hM : 4 ≤ M) :=
  pairLetterMap ((bandShortRowLetter (b := b) (δ := δ) hM) ∘ Fin.cast
    (congrArg (fun ν : YoungDiagram => ν.colLen 0)
      (YoungDiagram.transpose_transpose (ShortColumns.shape b δ)))) (bandLongColLetter (b := b) (δ := δ) hM)

lemma bandNELetter_injective {M b δ : ℕ} (hM : 4 ≤ M) :
    Function.Injective (@bandNELetter M b δ hM) :=
  pairLetterMap_injective _ _ (bandExtraLetter_injective _) (Fin.castLE_injective _)

lemma bandSWLetter_injective {M b δ : ℕ} (hM : 4 ≤ M) :
    Function.Injective (@bandSWLetter M b δ hM) :=
  pairLetterMap_injective _ _ ((Fin.castLE_injective _).comp (Fin.cast_injective _))
    (bandExtraLetter_injective _)

lemma candidateExtrasWord_eq {M b δ r : ℕ} (hM : 4 ≤ M)
    (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    candidateExtrasWord hM s₁ s₂ = positionProduct (candidateExtraSplit r)
      (letterLift (bandNELetter hM) (rowColumnWord s₁))
      (letterLift (bandSWLetter hM) (rowColumnWord (transposeTableau s₂))) := by
  unfold candidateExtrasWord rowColumnWord bandNELetter bandSWLetter
  rw [letterLift_wordTensor, letterLift_wordTensor, ← letterLift_comp]
  rw [polytabloid_doubleTranspose]

lemma bandNELetter_high {M b δ : ℕ} (hM : 4 ≤ M) (x) :
    2 ≤ ((finProdFinEquiv.symm (@bandNELetter M b δ hM x)).1).val := by
  simpa only [bandNELetter, pairLetterMap, Equiv.symm_apply_apply, bandLongRowLetter]
    using bandExtraLetter_high hM _ (finProdFinEquiv.symm x).1

lemma bandSWLetter_low {M b δ : ℕ} (hM : 4 ≤ M) (x) :
    ((finProdFinEquiv.symm (@bandSWLetter M b δ hM x)).1).val < 2 := by
  simp only [bandSWLetter, pairLetterMap, Equiv.symm_apply_apply,
    Function.comp_apply, bandShortRowLetter, Fin.val_castLE, Fin.val_cast]
  have h := (finProdFinEquiv.symm x).1.isLt
  have he := congrArg (fun μ : YoungDiagram => μ.colLen 0)
    (YoungDiagram.transpose_transpose (ShortColumns.shape b δ))
  have hh := ShortColumns.height_le b δ
  omega

theorem candidateExtrasWord_support {M b δ r : ℕ} (hM : 4 ≤ M) (flip : (ShortColumns.shape b δ).transpose = ShortColumns.shape (r/2) (r%2)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ))
    (η : YoungDiagram) (hη : η.card = 2*r) (t : Tableau (2*r) η)
    (he : ∀ i, Even (η.colLen i)) (hd : η.rowLen 0 ≤ 8) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep (2*r) _) (candidateExtrasWord hM s₁ s₂)).toRepresentation,
      F ≠ 0 := by
  rw [candidateExtrasWord_eq]
  exact ShortColumns.two_flipped r
    ((candidate M b δ).transpose.colLen 0 * (candidate M b δ).colLen 0) flip s₁ s₂ (bandNELetter hM) (bandSWLetter hM)
    (bandNELetter_injective hM) (bandSWLetter_injective hM)
    (fun a => 2 ≤ (finProdFinEquiv.symm a).1.val)
    (bandNELetter_high hM) (fun a => Nat.not_le.mpr (bandSWLetter_low hM a))
    (candidateExtraSplit r) η hη t he hd

theorem candidatePathWord_contraction {n M b δ r : ℕ} (hM : 4 ≤ M)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ))
    (rs : List ℕ) (hrs : ∀ a ∈ rs, 1 ≤ a ∧ a ≤ 4) (hn : rs.sum = 2*M-1) :
    ∃ N : ℕ → Fin ((candidate M b δ).transpose.colLen 0 * (candidate M b δ).colLen 0) → ℂ,
      (∀ i a, ¬candidatePathAlphabet M b δ a → N i a = 0) ∧
      dotProduct (blocks rs N)
        (relabelWord (finCongr hn).symm (candidatePathWord hM t s₁ s₂)) ≠ 0 := by
  classical
  obtain ⟨B,hB⟩ := Band.odd_path_common_basis
  let C : ℕ → Fin 4 → ℂ := fun i a => Band.extendFourBasis B i
    (Path.parts a).1 (Path.parts a).2
  let N : ℕ → Fin ((candidate M b δ).transpose.colLen 0 * (candidate M b δ).colLen 0) → ℂ :=
    fun i => Function.extend (bandPairSmallLetter hM) (C i) 0
  have hN : ∀ i a, N i (bandPairSmallLetter hM a) = C i a := fun i a =>
    (bandPairSmallLetter_injective hM).extend_apply (C i) 0 a
  refine ⟨N,?_,?_⟩
  · intro i a ha
    exact Function.extend_apply' (f := bandPairSmallLetter hM) (C i) (fun _ => 0) a ((bandPairSmallLetter_range hM a).not.mp ha)
  · rw [candidatePathWord_eq hM, map_smul, dotProduct_smul, smul_eq_mul]
    apply mul_ne_zero (pow_ne_zero _ (by norm_num))
    rw [relabelWord_letterLift, relabelWord_trans, ← relabelWord_letterLift]
    let e : Fin rs.sum ≃ Fin (2*(M-1)+1) := (finCongr hn).trans (candidatePathEquiv hM).symm
    change dotProduct (blocks rs N) (relabelWord e.symm (letterLift (bandPairSmallLetter hM)
      (Path.bandWord (M-1)))) ≠ 0
    rw [blocks_lift_relabel_pair rs e (bandPairSmallLetter hM) N C hN]
    have hraw : rs.sum = 2*(M-1)+1 := by omega
    convert hB (M-1) rs hrs hraw using 1
    congr 1

lemma bandSWLetter_high {M b δ : ℕ} (hM : 4 ≤ M) (x) :
    2 ≤ ((finProdFinEquiv.symm (@bandSWLetter M b δ hM x)).2).val := by
  simpa only [bandSWLetter, pairLetterMap, Equiv.symm_apply_apply, bandLongColLetter]
    using bandExtraLetter_high hM _ (finProdFinEquiv.symm x).2

lemma candidateExtrasWord_alphabet {M b δ r : ℕ} (hM : 4 ≤ M)
    (s₁ s₂ : Tableau r (ShortColumns.shape b δ)) :
    candidateExtrasWord hM s₁ s₂ ∈ alphabetSub (2*r) _
      (fun a => ¬candidatePathAlphabet M b δ a) := by
  rw [candidateExtrasWord_eq]
  apply positionProduct_alphabet
  · apply letterLift_mem_alphabet
    intro a ha
    exact Nat.not_lt.mpr (bandNELetter_high hM a) ha.1
  · apply letterLift_mem_alphabet
    intro a ha
    exact Nat.not_lt.mpr (bandSWLetter_high hM a) ha.2

theorem candidateExtrasWord_contraction {M b δ r : ℕ} (hM : 4 ≤ M) (flip : (ShortColumns.shape b δ).transpose = ShortColumns.shape (r/2) (r%2)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ))
    (η : YoungDiagram) (hη : η.card = 2*r)
    (he : ∀ i, Even (η.colLen i)) (hd : η.rowLen 0 ≤ 8)
    (rs : List ℕ) (hn : rs.sum = 2*r) (e : Columns.Cells rs ≃ η.cells)
    (er : ∀ c, (e c).val.1 = Columns.row c)
    (ec : ∀ c c', (e c).val.2 = (e c').val.2 ↔ Columns.col c = Columns.col c') :
    ∃ (g : Equiv.Perm (Fin rs.sum))
      (Q : ℕ → Fin ((candidate M b δ).transpose.colLen 0 * (candidate M b δ).colLen 0) → ℂ),
      (∀ i a, candidatePathAlphabet M b δ a → Q i a = 0) ∧
      dotProduct (blocks rs Q) (relabelWord g
        (relabelWord (finCongr hn).symm (candidateExtrasWord hM s₁ s₂))) ≠ 0 := by
  let u := canonicalTableau η hη
  have hs := candidateExtrasWord_support hM flip s₁ s₂ η hη u he hd
  let v : Tableau rs.sum η := (Columns.enumerate rs).trans e
  have hs' := (cyclic_support_relabel_iff (finCongr hn).symm u v
    (candidateExtrasWord hM s₁ s₂)).mpr hs
  obtain ⟨g,Q,hQ,hp⟩ := columns_necessary e er ec v _
    (fun a => ¬candidatePathAlphabet M b δ a)
    (relabelWord_alphabet _ _ _ (candidateExtrasWord_alphabet hM s₁ s₂)) hs'
  exact ⟨g,Q,fun i a ha => hQ i a (not_not_intro ha),hp⟩

theorem candidateBandWord_support_of_columns {n M b δ r d : ℕ}
    (hM : 4 ≤ M) (flip : (ShortColumns.shape b δ).transpose = ShortColumns.shape (r/2) (r%2)) (hd : d ≤ 4)
    (t : Tableau n (candidate M b δ)) (s₁ s₂ : Tableau r (ShortColumns.shape b δ))
    (ps : List (ℕ × ℕ)) (hp : (ps.map Prod.fst).sum = 2*M-1)
    (he : (ps.map Prod.snd).sum = 2*r)
    (ha : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d)
    (hb : ∀ p ∈ ps, p.2 ≠ 0 → p.1 = d) (hc : columnsAway (2*M-1) ps 0)
    (μ η : YoungDiagram) (hη : η.card = 2*r)
    (hηe : ∀ i, Even (η.colLen i)) (hηw : η.rowLen 0 ≤ 8)
    (Eμ : Columns.Cells (ps.map (fun p => p.1+p.2)) ≃ μ.cells)
    (Eμr : ∀ c, (Eμ c).val.1 = Columns.row c)
    (Eμc : ∀ c c', (Eμ c).val.2 = (Eμ c').val.2 ↔ Columns.col c = Columns.col c')
    (Eη : Columns.Cells (ps.map Prod.snd) ≃ η.cells)
    (Eηr : ∀ c, (Eη c).val.1 = Columns.row c)
    (Eηc : ∀ c c', (Eη c).val.2 = (Eη c').val.2 ↔ Columns.col c = Columns.col c')
    (s : Tableau (candidateBandSize t) μ) :
    ∃ F : Representation.IntertwiningMap (spechtRep s)
      (cyclic (wordRep _ _) (candidateBandWord hM t)).toRepresentation, F ≠ 0 := by
  obtain ⟨N,hN,hNp⟩ := candidatePathWord_contraction hM t s₁ s₂ (ps.map Prod.fst) (by
    intro a ha'
    obtain ⟨p,hp',rfl⟩ := List.mem_map.mp ha'
    exact ⟨(ha p hp').1,(ha p hp').2.trans hd⟩) hp
  obtain ⟨g,Q,hQ,hQp⟩ := candidateExtrasWord_contraction hM flip s₁ s₂ η hη hηe hηw
    (ps.map Prod.snd) he Eη Eηr Eηc
  let e := candidateBandSplit hM t s₁ s₂
  let f := splitPositions ps
  let p := (finCongr hp).symm
  let q := (finCongr he).symm.trans g
  let E := joinedPositionEquiv e f p q
  let z := relabelWord E (candidateBandWord hM t)
  let v := relabelWord p (candidatePathWord hM t s₁ s₂)
  let u := relabelWord q (candidateExtrasWord hM s₁ s₂)
  let c := signC (candidateBandRowShuffle hM t).val * signC (candidateBandColShuffle hM t).val
  have hz : ∀ w, z w ≠ 0 → clearSlots (candidatePathAlphabet M b δ) ps w := by
    intro w hw
    apply clearSlots_of_columnsAway (candidatePathAlphabet M b δ) ps 0 hc w
    intro i h₁ h₂
    have H := candidateBandWord_path_clearance hM t (w ∘ E) hw
      (e.symm (Sum.inl (finCongr hp i))) (finCongr hp i)
      (candidateBandSplit_path hM t s₁ s₂ _) (by change 4 ≤ i.val; omega)
      (by change i.val+4 < 2*M-1; omega)
    change candidatePathAlphabet M b δ (w (E (e.symm (Sum.inl (finCongr hp i))))) at H
    dsimp only [E] at H
    rw [joinedPositionEquiv_left, show p (finCongr hp i) = i from
      (finCongr hp).symm_apply_apply i] at H
    exact H
  have hsep : coordinateProjection
      (wordSector (fun i => (f i).isLeft = true) (candidatePathAlphabet M b δ)) z =
      c • positionProduct f v u := by
    rw [coordinateProjection_relabel_split e f p q, candidateBandWord_separated hM t s₁ s₂,
      map_smul, relabelWord_positionProduct]
  have hsign {k : ℕ} (g : Equiv.Perm (Fin k)) : signC g ≠ 0 := by
    have H := signC_mul_self g
    intro hz
    rw [hz,zero_mul] at H
    exact zero_ne_one H
  have hc' : c ≠ 0 := mul_ne_zero (hsign _) (hsign _)
  have Hpair := band_contraction_factor N Q (candidatePathAlphabet M b δ) ps
    (fun p hp => (ha p hp).2) hb hN hQ z hz v u c hsep
  have hnon : dotProduct (blocks (ps.map (fun p => p.1+p.2)) (joinedFlag d N Q)) z ≠ 0 := by
    rw [Hpair]
    exact mul_ne_zero hc' (mul_ne_zero hNp (by
      change dotProduct (blocks (ps.map Prod.snd) Q)
        (relabelWord ((finCongr he).symm.trans g) (candidateExtrasWord hM s₁ s₂)) ≠ 0
      rw [← relabelWord_trans]
      exact hQp))
  have hs := columns_sufficient Eμ Eμr Eμc ((Columns.enumerate _).trans Eμ) z
    (joinedFlag d N Q) hnon
  exact (cyclic_support_relabel_iff E s ((Columns.enumerate _).trans Eμ)
    (candidateBandWord hM t)).mp hs

#print axioms candidateBandWord_support_of_columns
end
end OAI.UniversalTensorSquare.Double
