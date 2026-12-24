import KiwiLean.S0047.SignedContractionKernel

/-! A nonzero contraction against a literal ± polytabloid pair witnesses positive
multiplicity in the physical Specht-square exchange eigenspace. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private lemma eigen_on_orbit {n d : ℕ} (p : Bool) (q : WordSpace n (d*d))
    (hq : pairFlip n d q = flipSign ℂ p • q) (x : WordSpace n (d*d))
    (hx : x ∈ (cyclic (wordRep n (d*d)) q).toSubmodule) : pairFlip n d x = flipSign ℂ p • x := by
  change x ∈ Submodule.span ℂ _ at hx
  induction hx using Submodule.span_induction with
  | mem x hx =>
    obtain ⟨g,rfl⟩ := hx
    exact (LinearMap.congr_fun ((pairFlip n d).isIntertwining' g) q).trans
      ((congrArg (wordRep n (d*d) g) hq).trans (map_smul _ _ _))
  | zero => simp
  | add x y _ _ hx hy => rw [map_add,smul_add,hx,hy]
  | smul c x _ hx => rw [map_smul,hx,smul_comm]

private lemma embedded_lift {G X Y : Type*} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ G X} {σ : Representation ℂ G Y}
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f)
    (S : Subrepresentation σ) (hS : S ≤ f.range) (z : S.toSubmodule) :
    f (intertwiningLiftSubrep f hf S hS z) = z.val := by
  let E := intertwiningRangeEquiv f hf
  let y : f.range := ⟨z.val,hS z.property⟩
  unfold intertwiningLiftSubrep
  exact congrArg (fun w : f.range => (w : Y)) (E.apply_symm_apply y)

theorem signed_positive_of_contraction {n : ℕ} {α μ : YoungDiagram}
    (a u v : Tableau n α) (t s : Tableau n μ) (p : Bool)
    (L : Fin (μ.colLen 0) → Fin (α.colLen 0 * α.colLen 0) → ℂ)
    (h : dotProduct (wordMap L (polytabloid s)) (signedPair p u v) ≠ 0) :
    0 < signedMultiplicity a t p := by
  let q := signedPair p u v
  let σ := wordRep n (α.colLen 0 * α.colLen 0)
  let R := (spechtRep a).tprod (spechtRep a)
  let M := spechtTensorMap a a
  let S := cyclic σ q
  have hS : S ≤ M.range := (cyclic_le _ _ _).mpr (signed_raw_range a u v p)
  let lift := @intertwiningLiftSubrep (Equiv.Perm (Fin n)) (Specht a ⊗[ℂ] Specht a)
    (WordSpace n (α.colLen 0 * α.colLen 0)) _ _ _ _ _ R σ M (spechtTensorMap_injective a a) S hS
  have left (z : S.toSubmodule) : M (lift z) = z.val :=
    @embedded_lift (Equiv.Perm (Fin n)) (Specht a ⊗[ℂ] Specht a) (WordSpace n (α.colLen 0 * α.colLen 0))
      _ _ _ _ _ R σ M (spechtTensorMap_injective a a) S hS z
  let E := signedSquare (spechtRep a) p
  have hE (z : S.toSubmodule) : lift z ∈ E.toSubmodule := by
    apply Module.End.mem_eigenspace_iff.mpr
    apply spechtTensorMap_injective a a
    change M (TensorProduct.comm ℂ _ _ (lift z)) = M (flipSign ℂ p • lift z)
    rw [map_smul,left]
    exact (pairFlip_spechtTensorMap a (lift z)).symm.trans (by
      change pairFlip _ _ (M (lift z)) = flipSign ℂ p • z.val
      rw [left]; exact eigen_on_orbit p q (pairFlip_signedPair p u v) z.val z.property)
  let φ : Representation.IntertwiningMap S.toRepresentation E.toRepresentation := {
    toLinearMap := lift.toLinearMap.codRestrict E.toSubmodule hE
    isIntertwining' := fun g => by
      apply LinearMap.ext; intro z; apply Subtype.ext; exact LinearMap.congr_fun (lift.isIntertwining' g) z }
  obtain ⟨f,hf⟩ := hom_to_cyclic_of_pair L (spechtSub t) ⟨polytabloid s,polytabloid_mem_all t s⟩ q (signedPair_real p u v) h
  apply (signedMultiplicity_pos_iff a t p).mpr
  refine ⟨φ.comp f,?_⟩
  intro he; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro x; apply Subtype.ext
  have H := congrArg (fun T : Representation.IntertwiningMap (spechtRep t) E.toRepresentation => (T x).val) he
  change lift (f x) = 0 at H
  exact (left (f x)).symm.trans ((congrArg M H).trans (map_zero M))

#print axioms signed_positive_of_contraction
end
end KiwiLean.S0047.Contraction
