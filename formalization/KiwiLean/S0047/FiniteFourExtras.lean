import KiwiLean.S0047.FiniteFourDetect

/-! The two even partitions with at most two rows support the paired
four-cell arms. The restriction step adapts OpenAI Universal Tensor
Squares, Band, at adc7f1241b42.
See formalization/optional/s0047-split-square/LICENSE-openai-math. -/
namespace OAI.Saxl.ShortColumns
noncomputable section
open scoped TensorProduct
set_option maxHeartbeats 1500000

lemma lift_even_hook (s : Tableau 4 (shape 1 2))
    (μ : YoungDiagram) (t : Tableau 4 μ) (hp : RowParity 0 μ) (hd : μ.colLen 0 ≤ 2) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (signTwist (rowColumnCyclic s).toRepresentation), F ≠ 0 := by
  by_cases small : μ.colLen 0 ≤ 1
  · have et : polytabloid t = Pi.single (rowWord t) 1 := by
      classical
      funext w
      have e : w = rowWord t := by
        funext i
        apply Fin.ext
        have := (w i).isLt
        have := (rowWord t i).isLt
        omega
      subst w
      simp [polytabloid_rowWord]
    let L : Fin (μ.colLen 0) → Fin ((shape 1 2).colLen 0 * (shape 1 2).colLen 0) → ℂ :=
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
    exact sign_rowColumn_support_of_columnSquare s (spechtRep t) g hg
  have E := Four.rows_even t hp (by omega)
  subst μ
  obtain ⟨g,hg⟩ := Four.arbitrary s t
  exact sign_rowColumn_support_of_columnSquare s (spechtRep t) g hg

theorem two_hook (d : ℕ) (s₁ s₂ : Tableau 4 (shape 1 2))
    (φ : Fin ((shape 1 2).transpose.colLen 0 *
      (shape 1 2).colLen 0) → Fin d)
    (ψ : Fin ((shape 1 2).transpose.transpose.colLen 0 *
      (shape 1 2).transpose.colLen 0) → Fin d)
    (hφ : Function.Injective φ) (hψ : Function.Injective ψ)
    (A : Fin d → Prop) (hA : ∀ x, A (φ x)) (hB : ∀ x, ¬ A (ψ x))
    (e : Fin (2*4) ≃ Fin 4 ⊕ Fin 4)
    (η : YoungDiagram) (hη : η.card = 2*4) (t : Tableau (2*4) η)
    (he : ∀ i, Even (η.colLen i)) (hd : η.rowLen 0 ≤ 4) :
    ∃ F : Representation.IntertwiningMap (spechtRep t)
      (cyclic (wordRep (2*4) d) (positionProduct e
        (letterLift φ (rowColumnWord s₁))
        (letterLift ψ (rowColumnWord (transposeTableau s₂))))).toRepresentation,
      F ≠ 0 := by
  obtain ⟨α,β,ta,tb,tt,e₀,ha,hb,hpa,hpb,f,hf⟩ :=
    even_rows_restriction 4 2 η.transpose (by rwa [transpose_card])
      (by simpa only [YoungDiagram.rowLen_transpose] using he)
      (by simpa only [YoungDiagram.colLen_transpose] using hd)
  obtain ⟨fa,hfa⟩ := lift_even_hook s₁ α ta hpa ha
  obtain ⟨fb,hfb⟩ := lift_even_hook s₂ β tb hpb hb
  let Ga := signTwistMap (cyclicMap (letterLift φ) (rowColumnWord s₁))
  have hGa : Function.Injective Ga := cyclicMap_injective _ _ (letterLift_injective φ hφ)
  let E := rowColumnTransposeCyclicEquiv s₂
  let Gb := signTwistMap ((cyclicMap (letterLift ψ) (rowColumnWord (transposeTableau s₂))).comp
    E.symm.toIntertwiningMap)
  have hGb : Function.Injective Gb := (cyclicMap_injective _ _ (letterLift_injective ψ hψ)).comp E.symm.injective
  let Fa := Ga.comp fa
  let Fb := Gb.comp fb
  have hFa : Function.Injective Fa := by
    let := specht_irreducible ta
    exact hGa.comp ((Representation.IsIrreducible.injective_or_eq_zero fa).resolve_right hfa)
  have hFb : Function.Injective Fb := by
    let := specht_irreducible tb
    exact hGb.comp ((Representation.IsIrreducible.injective_or_eq_zero fb).resolve_right hfb)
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

#print axioms two_hook
end
end OAI.Saxl.ShortColumns
