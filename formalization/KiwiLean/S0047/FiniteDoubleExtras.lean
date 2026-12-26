import KiwiLean.S0047.EnlargedBandSrcBandTwoExtras

/-! Variant for the wider first row, adapting the marked-band
argument from OpenAI Universal Tensor Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.Saxl.ShortColumns
noncomputable section
open scoped TensorProduct

set_option maxHeartbeats 1800000

lemma lift_given (r d : ℕ) {β : YoungDiagram} (eq : β = shape (r/2) (r%2)) (s : Tableau r β)
    (φ : Fin (β.transpose.colLen 0 *
      β.colLen 0) → Fin d) (hφ : Function.Injective φ)
    (μ : YoungDiagram) (t : Tableau r μ) (hp : RowParity (r%2) μ)
    (hd : μ.colLen 0 ≤ 4) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (signTwist (cyclic (wordRep r d) (letterLift φ (rowColumnWord s))).toRepresentation),
      Function.Injective F := by
  subst β
  exact one_extra_lifted r d s φ hφ μ t hp hd

lemma lift_flipped (r d : ℕ) {β : YoungDiagram} (eq : β.transpose = shape (r/2) (r%2)) (s : Tableau r β)
    (φ : Fin (β.transpose.colLen 0 *
      β.colLen 0) → Fin d) (hφ : Function.Injective φ)
    (μ : YoungDiagram) (t : Tableau r μ) (hp : RowParity (r%2) μ)
    (hd : μ.colLen 0 ≤ 4) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (signTwist (cyclic (wordRep r d) (letterLift φ (rowColumnWord s))).toRepresentation),
      Function.Injective F := by
  have pre (γ : YoungDiagram) (e : γ = shape (r/2) (r%2)) (v : Tableau r γ) :
      ∃ F : Representation.IntertwiningMap (spechtRep t)
        (signTwist (rowColumnCyclic v).toRepresentation), F ≠ 0 := by
    subst γ
    exact one_extra_degree (r/2) (r%2) r (by omega) (by omega) v μ t hp hd
  obtain ⟨f,hf⟩ := pre β.transpose eq (transposeTableau s)
  let E := rowColumnTransposeCyclicEquiv s
  let G := signTwistMap ((cyclicMap (letterLift φ) (rowColumnWord s)).comp E.toIntertwiningMap)
  have hG : Function.Injective G := (cyclicMap_injective _ _ (letterLift_injective φ hφ)).comp E.injective
  let := specht_irreducible t
  exact ⟨G.comp f, hG.comp ((Representation.IsIrreducible.injective_or_eq_zero f).resolve_right hf)⟩

theorem two_flipped (r d : ℕ) {β₀ : YoungDiagram} (eq : β₀.transpose = shape (r/2) (r%2)) (s₁ s₂ : Tableau r β₀)
    (φ : Fin (β₀.transpose.colLen 0 *
      β₀.colLen 0) → Fin d)
    (ψ : Fin (β₀.transpose.transpose.colLen 0 *
      β₀.transpose.colLen 0) → Fin d)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (A : Fin d → Prop) (hA : ∀ x, A (φ x)) (hB : ∀ x, ¬ A (ψ x))
    (e : Fin (2*r) ≃ Fin r ⊕ Fin r)
    (η : YoungDiagram) (hη : η.card = 2*r) (t : Tableau (2*r) η)
    (he : ∀ i, Even (η.colLen i)) (hd : η.rowLen 0 ≤ 8) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep (2*r) d) (positionProduct e
        (letterLift φ (rowColumnWord s₁))
        (letterLift ψ (rowColumnWord (transposeTableau s₂))))).toRepresentation,
      F ≠ 0 := by
  obtain ⟨α,β,ta,tb,tt,e₀,ha,hb,hpa,hpb,f,hf⟩ :=
    even_rows_restriction r 4 η.transpose (by rwa [transpose_card])
      (by simpa only [YoungDiagram.rowLen_transpose] using he)
      (by simpa only [YoungDiagram.colLen_transpose] using hd)
  obtain ⟨Fa,hFa⟩ := lift_flipped r d eq s₁ φ hφ α ta hpa ha
  obtain ⟨Fb,hFb⟩ := lift_given r d eq (transposeTableau s₂) ψ hψ β tb hpb hb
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

#print axioms two_flipped
end
end OAI.Saxl.ShortColumns
