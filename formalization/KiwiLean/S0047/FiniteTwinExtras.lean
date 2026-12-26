import KiwiLean.S0047.FiniteDoubleExtras
import KiwiLean.S0047.EnlargedBandSrcContractionGeneralDetection

/-! A diagonal contraction supports one-row partitions in any column square.
The restriction step adapts the marked-band argument from OpenAI Universal
Tensor Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.Saxl.ShortColumns
noncomputable section
open scoped TensorProduct

set_option maxHeartbeats 1800000

lemma diagonal_pair {r d : ℕ} (x : WordSpace r d) {m : ℕ} (a : Fin r → Fin m) :
    dotProduct (wordMap (fun (_ : Fin m) (i : Fin (d*d)) =>
      if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then (1:ℂ) else 0)
      (Pi.single a 1)) (wordTensor r d d (x ⊗ₜ[ℂ] x)) = dotProduct x x := by
  classical
  let E : (Fin r → Fin (d*d)) ≃ (Fin r → Fin d) × (Fin r → Fin d) :=
    ⟨fun w => (splitLeft w,splitRight w),fun z => mergeWords z.1 z.2,
      merge_split,fun z => by simp⟩
  unfold dotProduct
  rw [← Equiv.sum_comp E.symm,Fintype.sum_prod_type]
  refine Finset.sum_congr rfl ?_
  intro w _
  rw [Finset.sum_eq_single w]
  · change wordMap _ (Pi.single a 1) (mergeWords w w) * wordTensor r d d
      (x ⊗ₜ[ℂ] x) (mergeWords w w) = _
    rw [wordMap_single,wordTensor_tmul,splitLeft_merge,splitRight_merge]
    simp [mergeWords]
  · intro j _ hj
    change wordMap _ (Pi.single a 1) (mergeWords w j) * wordTensor r d d
      (x ⊗ₜ[ℂ] x) (mergeWords w j) = 0
    rw [wordMap_single]
    obtain ⟨i,hi⟩ := Function.ne_iff.mp (Ne.symm hj)
    exact mul_eq_zero_of_left (Finset.prod_eq_zero (Finset.mem_univ i)
      (by simp [mergeWords, hi])) _
  · simp

lemma lift_single (r d : ℕ) {β : YoungDiagram} (s : Tableau r β)
    (φ : Fin (β.transpose.colLen 0 *
      β.colLen 0) → Fin d) (hφ : Function.Injective φ)
    (μ : YoungDiagram) (t : Tableau r μ) (hd : μ.colLen 0 ≤ 1) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (signTwist (cyclic (wordRep r d) (letterLift φ (rowColumnWord s))).toRepresentation),
      Function.Injective F := by
  classical
  have et : polytabloid t = Pi.single (rowWord t) 1 := by
    funext w
    have e : w = rowWord t := by
      funext i
      apply Fin.ext
      have := (w i).isLt
      have := (rowWord t i).isLt
      omega
    subst w
    simp [polytabloid_rowWord]
  let L : Fin (μ.colLen 0) → Fin (β.colLen 0 * β.colLen 0) → ℂ :=
    fun _ i => if (finProdFinEquiv.symm i).1 = (finProdFinEquiv.symm i).2 then 1 else 0
  have pair : dotProduct (wordMap L (polytabloid t)) (columnSquareWord s) ≠ 0 := by
    rw [et,columnSquareWord]
    dsimp only [L]
    rw [diagonal_pair]
    intro h
    conv at h => lhs; rhs; rw [← polytabloid_real s]
    let : PartialOrder ℂ := RCLike.toPartialOrder
    let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
    exact polytabloid_ne_zero s (dotProduct_self_star_eq_zero.mp h)
  obtain ⟨g,hg⟩ := specht_to_cyclic_of_pair t L (columnSquareWord s) pair
  obtain ⟨f,hf⟩ := sign_rowColumn_support_of_columnSquare s (spechtRep t) g hg
  let G := signTwistMap (cyclicMap (letterLift φ) (rowColumnWord s))
  have hG : Function.Injective G := cyclicMap_injective _ _ (letterLift_injective φ hφ)
  let := specht_irreducible t
  exact ⟨G.comp f, hG.comp ((Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf)⟩

theorem two_narrow (r d : ℕ) {β₀ : YoungDiagram} (s₁ s₂ : Tableau r β₀)
    (φ : Fin (β₀.transpose.colLen 0 *
      β₀.colLen 0) → Fin d)
    (ψ : Fin (β₀.transpose.transpose.colLen 0 *
      β₀.transpose.colLen 0) → Fin d)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (A : Fin d → Prop) (hA : ∀ x, A (φ x)) (hB : ∀ x, ¬ A (ψ x))
    (e : Fin (2*r) ≃ Fin r ⊕ Fin r)
    (η : YoungDiagram) (hη : η.card = 2*r) (t : Tableau (2*r) η)
    (he : ∀ i, Even (η.colLen i)) (hd : η.rowLen 0 ≤ 2) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep (2*r) d) (positionProduct e
        (letterLift φ (rowColumnWord s₁))
        (letterLift ψ (rowColumnWord (transposeTableau s₂))))).toRepresentation,
      F ≠ 0 := by
  obtain ⟨α,β,ta,tb,tt,e₀,ha,hb,_hpa,_hpb,f,hf⟩ :=
    even_rows_restriction r 1 η.transpose (by rwa [transpose_card])
      (by simpa only [YoungDiagram.rowLen_transpose] using he)
      (by simpa only [YoungDiagram.colLen_transpose] using hd)
  obtain ⟨Fa,hFa⟩ := lift_single r d s₁ φ hφ α ta ha
  obtain ⟨Fb,hFb⟩ := lift_single r d (transposeTableau s₂) ψ hψ β tb hb
  have hs := signed_external_cyclic_support (spechtRep tt) (spechtRep ta) (spechtRep tb)
    e₀ (letterLift φ (rowColumnWord s₁)) (letterLift ψ (rowColumnWord (transposeTableau s₂))) A
    (letterLift_mem_alphabet A φ hA _) (letterLift_mem_alphabet (fun x => ¬ A x) ψ hB _)
    Fa Fb hFa hFb f hf
  rw [cyclic_positionProduct_eq e₀ e] at hs
  obtain ⟨H,hH⟩ := hs
  have hEq := specht_sign_transpose t
  change Nonempty ((spechtRep t).Equiv
    (signTwist (spechtSub (transposeTableau t)).toRepresentation)) at hEq
  rw [spechtSub_tableau_independent (transposeTableau t) tt] at hEq
  obtain ⟨E⟩ := hEq
  refine ⟨H.comp E.toIntertwiningMap, ?_⟩
  intro hz
  apply hH
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro x
  obtain ⟨y,rfl⟩ := E.surjective x
  exact congrArg (fun K => K y) hz

#print axioms two_narrow
end
end OAI.Saxl.ShortColumns
