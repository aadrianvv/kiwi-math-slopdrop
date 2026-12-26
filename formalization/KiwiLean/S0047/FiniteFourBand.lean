import KiwiLean.S0047.FiniteDoubleBand
import KiwiLean.S0047.FiniteFourExtras

/-! Variant for the wider first row, adapting the marked-band
argument from OpenAI Universal Tensor Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.UniversalTensorSquare.Double
noncomputable section
open scoped TensorProduct
open OAI.Saxl OAI.Saxl.FlagColumns
set_option maxHeartbeats 1800000

theorem candidateExtrasWord_support_hook {M : ℕ} (hM : 4 ≤ M) (s₁ s₂ : Tableau 4 (ShortColumns.shape 1 2))
    (η : YoungDiagram) (hη : η.card = 2*4) (t : Tableau (2*4) η)
    (he : ∀ i, Even (η.colLen i)) (hd : η.rowLen 0 ≤ 4) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep (2*4) _) (candidateExtrasWord hM s₁ s₂)).toRepresentation,
      F ≠ 0 := by
  rw [candidateExtrasWord_eq]
  exact ShortColumns.two_hook
    ((candidate M 1 2).transpose.colLen 0 * (candidate M 1 2).colLen 0) s₁ s₂ (bandNELetter hM) (bandSWLetter hM)
    (bandNELetter_injective hM) (bandSWLetter_injective hM)
    (fun a => 2 ≤ (finProdFinEquiv.symm a).1.val)
    (bandNELetter_high hM) (fun a => Nat.not_le.mpr (bandSWLetter_low hM a))
    (candidateExtraSplit 4) η hη t he hd

theorem candidateExtrasWord_contraction_hook {M : ℕ} (hM : 4 ≤ M) (s₁ s₂ : Tableau 4 (ShortColumns.shape 1 2))
    (η : YoungDiagram) (hη : η.card = 2*4)
    (he : ∀ i, Even (η.colLen i)) (hd : η.rowLen 0 ≤ 4)
    (rs : List ℕ) (hn : rs.sum = 2*4) (e : Columns.Cells rs ≃ η.cells)
    (er : ∀ c, (e c).val.1 = Columns.row c)
    (ec : ∀ c c', (e c).val.2 = (e c').val.2 ↔ Columns.col c = Columns.col c') :
    ∃ (g : Equiv.Perm (Fin rs.sum))
      (Q : ℕ → Fin ((candidate M 1 2).transpose.colLen 0 * (candidate M 1 2).colLen 0) → ℂ),
      (∀ i a, candidatePathAlphabet M 1 2 a → Q i a = 0) ∧
      dotProduct (blocks rs Q) (relabelWord g
        (relabelWord (finCongr hn).symm (candidateExtrasWord hM s₁ s₂))) ≠ 0 := by
  let u := canonicalTableau η hη
  have hs := candidateExtrasWord_support_hook hM s₁ s₂ η hη u he hd
  let v : Tableau rs.sum η := (Columns.enumerate rs).trans e
  have hs' := (cyclic_support_relabel_iff (finCongr hn).symm u v
    (candidateExtrasWord hM s₁ s₂)).mpr hs
  obtain ⟨g,Q,hQ,hp⟩ := columns_necessary e er ec v _
    (fun a => ¬candidatePathAlphabet M 1 2 a)
    (relabelWord_alphabet _ _ _ (candidateExtrasWord_alphabet hM s₁ s₂)) hs'
  exact ⟨g,Q,fun i a ha => hQ i a (not_not_intro ha),hp⟩

theorem candidateBandWord_support_of_columns_hook {n M d : ℕ}
    (hM : 4 ≤ M) (hd : d ≤ 4)
    (t : Tableau n (candidate M 1 2)) (s₁ s₂ : Tableau 4 (ShortColumns.shape 1 2))
    (ps : List (ℕ × ℕ)) (hp : (ps.map Prod.fst).sum = 2*M-1)
    (he : (ps.map Prod.snd).sum = 2*4)
    (ha : ∀ p ∈ ps, 1 ≤ p.1 ∧ p.1 ≤ d)
    (hb : ∀ p ∈ ps, p.2 ≠ 0 → p.1 = d) (hc : columnsAway (2*M-1) ps 0)
    (μ η : YoungDiagram) (hη : η.card = 2*4)
    (hηe : ∀ i, Even (η.colLen i)) (hηw : η.rowLen 0 ≤ 4)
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
  obtain ⟨g,Q,hQ,hQp⟩ := candidateExtrasWord_contraction_hook hM s₁ s₂ η hη hηe hηw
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
  have hz : ∀ w, z w ≠ 0 → clearSlots (candidatePathAlphabet M 1 2) ps w := by
    intro w hw
    apply clearSlots_of_columnsAway (candidatePathAlphabet M 1 2) ps 0 hc w
    intro i h₁ h₂
    have H := candidateBandWord_path_clearance hM t (w ∘ E) hw
      (e.symm (Sum.inl (finCongr hp i))) (finCongr hp i)
      (candidateBandSplit_path hM t s₁ s₂ _) (by change 4 ≤ i.val; omega)
      (by change i.val+4 < 2*M-1; omega)
    change candidatePathAlphabet M 1 2 (w (E (e.symm (Sum.inl (finCongr hp i))))) at H
    dsimp only [E] at H
    rw [joinedPositionEquiv_left, show p (finCongr hp i) = i from
      (finCongr hp).symm_apply_apply i] at H
    exact H
  have hsep : coordinateProjection
      (wordSector (fun i => (f i).isLeft = true) (candidatePathAlphabet M 1 2)) z =
      c • positionProduct f v u := by
    rw [coordinateProjection_relabel_split e f p q, candidateBandWord_separated hM t s₁ s₂,
      map_smul, relabelWord_positionProduct]
  have hsign {k : ℕ} (g : Equiv.Perm (Fin k)) : signC g ≠ 0 := by
    have H := signC_mul_self g
    intro hz
    rw [hz,zero_mul] at H
    exact zero_ne_one H
  have hc' : c ≠ 0 := mul_ne_zero (hsign _) (hsign _)
  have Hpair := band_contraction_factor N Q (candidatePathAlphabet M 1 2) ps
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

#print axioms candidateBandWord_support_of_columns_hook
end
end OAI.UniversalTensorSquare.Double
