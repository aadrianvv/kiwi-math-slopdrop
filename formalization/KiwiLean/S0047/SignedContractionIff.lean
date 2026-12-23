import KiwiLean.S0047.SignedContractionSeparation

namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

theorem contraction_of_signed_positive {n : ℕ} {α μ : YoungDiagram}
    (a : Tableau n α) (t : Tableau n μ) (p : Bool) (hp : 0 < signedMultiplicity a t p) :
    ∃ (u v : Tableau n α) (L : Fin (μ.colLen 0) → Fin (α.colLen 0 * α.colLen 0) → ℂ),
      dotProduct (wordMap L (polytabloid t)) (signedPair p u v) ≠ 0 := by
  classical
  obtain ⟨f,hf⟩ := (signedMultiplicity_pos_iff a t p).mp hp
  let R := (spechtRep a).tprod (spechtRep a)
  let E : Subrepresentation R := signedSquare (spechtRep a) p
  let inc : Representation.IntertwiningMap E.toRepresentation R := {
    toLinearMap := E.toSubmodule.subtype, isIntertwining' := fun _ => rfl }
  let σ := wordRep n (α.colLen 0 * α.colLen 0)
  let T : Representation.IntertwiningMap (spechtRep t) σ := (spechtTensorMap a a).comp (inc.comp f)
  have hT : T ≠ 0 := by
    intro he; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v; apply Subtype.ext
    apply spechtTensorMap_injective a a
    unfold T at he
    exact (DFunLike.congr_fun he v).trans (map_zero (spechtTensorMap a a)).symm
  let x : Specht t := ⟨polytabloid t,mem_cyclic _ _⟩
  have hx : x ≠ 0 := fun h => polytabloid_ne_zero t (congrArg Subtype.val h)
  let := specht_irreducible t
  have hinj : Function.Injective T :=
    (Representation.IsIrreducible.injective_or_eq_zero (W:=WordSpace n (α.colLen 0 * α.colLen 0)) T).resolve_right hT
  have htx : T x ≠ 0 := fun he => hx (hinj (he.trans (map_zero T).symm))
  let Z := T x
  obtain ⟨u,v,huv⟩ := rawPair_detect a (f x).val htx
  have Hz : pairFlip _ _ Z = flipSign ℂ p • Z := by
    change pairFlip _ _ (spechtTensorMap a a (f x).val) = flipSign ℂ p • spechtTensorMap a a (f x).val
    rw [pairFlip_spechtTensorMap,←map_smul]
    exact congrArg (spechtTensorMap a a) (Module.End.mem_eigenspace_iff.mp (f x).property)
  have hZ : dotProduct Z (signedPair p u v) ≠ 0 := by
    rw [signedPair_test p u v Z Hz]
    exact mul_ne_zero (by norm_num) huv
  let S := spechtSub t
  have hs : ∀ z ∈ S.toSubmodule, star z ∈ S.toSubmodule := fun _ hy => cyclic_star _ (polytabloid_real t) hy
  let P := subrepProject S hs
  have H : P (polytabloid t) = x := (subrepSelfDual S hs).symm_apply_apply x
  let K := T.comp P
  have hK : dotProduct (K (polytabloid t)) (signedPair p u v) ≠ 0 := by
    change dotProduct (T (P (polytabloid t))) _ ≠ 0; rw [H]; exact hZ
  obtain ⟨L,hL⟩ := wordMap_detects_intertwiner K (polytabloid t) (signedPair p u v) hK
  exact ⟨u,v,L,hL⟩

/-- All signed Specht multiplicity positivity questions have the exact word-contraction
semantics used in the polynomial product argument. The signs in this criterion cannot
be replaced by vanilla Kronecker positivity. -/
theorem signed_positive_iff_contraction {n : ℕ} {α μ : YoungDiagram} (a : Tableau n α)
    (t : Tableau n μ) (p : Bool) : 0 < signedMultiplicity a t p ↔
      ∃ (u v : Tableau n α) (L : Fin (μ.colLen 0) → Fin (α.colLen 0 * α.colLen 0) → ℂ),
        dotProduct (wordMap L (polytabloid t)) (signedPair p u v) ≠ 0 := by
  refine ⟨contraction_of_signed_positive a t p,?_⟩
  rintro ⟨u,v,L,h⟩
  exact signed_positive_of_contraction a u v t t p L h

#print axioms signed_positive_iff_contraction
end
end KiwiLean.S0047.Contraction
