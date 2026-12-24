import KiwiLean.S0047.ProjectedWordMask
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

/-! Exact signed contraction criterion after a real equivariant word compression,
including rectangular per-letter inclusions followed by a coordinate projection. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private def dotL {n d : ℕ} (x : WordSpace n d) : Module.Dual ℂ (WordSpace n d) where
  toFun := dotProduct x
  map_add' _ _ := dotProduct_add _ _ _
  map_smul' c _ := dotProduct_smul c _ _

private def combine {n d : ℕ} (p : Bool) : Module.End ℂ (WordSpace n (d*d)) :=
  LinearMap.id + flipSign ℂ p • (pairFlip n d).toLinearMap

private theorem combine_pair {n : ℕ} {α : YoungDiagram} (u v : Tableau n α) (p : Bool) :
    combine p (rawPair u v) = signedPair p u v := by
  change rawPair u v + flipSign ℂ p • pairFlip n _ (rawPair u v) = _
  rw [pairFlip_raw,signedPair]

private theorem combine_eigen {n : ℕ} {α : YoungDiagram} (a : Tableau n α) (p : Bool)
    (z : (signedSquare (spechtRep a) p).toSubmodule) :
    combine p (spechtTensorMap a a z.val) = (2:ℂ) • spechtTensorMap a a z.val := by
  have he : TensorProduct.comm ℂ _ _ z.val = flipSign ℂ p • z.val :=
    Module.End.mem_eigenspace_iff.mp z.property
  change spechtTensorMap a a z.val + flipSign ℂ p • pairFlip n _ (spechtTensorMap a a z.val) = _
  rw [pairFlip_spechtTensorMap,he,map_smul,smul_smul]
  cases p <;> simp [flipSign,two_smul]

private theorem detect_compressed {n e : ℕ} {α : YoungDiagram} (a : Tableau n α) (p : Bool)
    (A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e))
    (hA : ∀ x, star (A x) = A (star x))
    (Z : WordSpace n e) (hZ : Z ∈ (compressedMap a p A).range) (hn : Z ≠ 0) :
    ∃ (u v : Tableau n α), dotProduct Z (A (signedPair p u v)) ≠ 0 := by
  classical
  by_contra h
  push Not at h
  let R := (dotL (star Z)).comp (A.toLinearMap.comp (combine p))
  have hr (u v : Tableau n α) : R (rawPair u v) = 0 := by
    change dotProduct (star Z) (A (combine p (rawPair u v))) = 0
    rw [combine_pair,Matrix.star_dotProduct,hA,signedPair_real,dotProduct_comm (A _) Z,h u v,star_zero]
  obtain ⟨z,hz⟩ := hZ
  change A (spechtTensorMap a a z.val) = Z at hz
  have he : R (spechtTensorMap a a z.val) = 0 := spechtTensor_linear_ext a a R hr z.val
  change dotL (star Z) (A (combine p (spechtTensorMap a a z.val))) = 0 at he
  rw [combine_eigen,map_smul,map_smul,hz,smul_eq_mul] at he
  have hdot : dotProduct (star Z) Z = 0 := (mul_eq_zero.mp he).resolve_left (by norm_num)
  let : PartialOrder ℂ := RCLike.toPartialOrder
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  exact hn (dotProduct_star_self_eq_zero.mp hdot)

theorem compressed_iff_contraction {n e : ℕ} {α μ : YoungDiagram} (a : Tableau n α) (t : Tableau n μ) (p : Bool)
    (A : Representation.IntertwiningMap (wordRep n (α.colLen 0 * α.colLen 0)) (wordRep n e))
    (hA : ∀ x, star (A x) = A (star x)) :
    CompressedOccurrence a t p A ↔ ∃ (u v : Tableau n α) (L : Fin (μ.colLen 0) → Fin e → ℂ),
      dotProduct (wordMap L (polytabloid t)) (A (signedPair p u v)) ≠ 0 := by
  classical
  let S := (compressedMap a p A).range
  let U := spechtSub t
  have hs : ∀ z ∈ U.toSubmodule, star z ∈ U.toSubmodule :=
    fun _ hy => cyclic_star _ (polytabloid_real t) hy
  let P := subrepProject U hs
  let x : Specht t := ⟨polytabloid t,mem_cyclic _ _⟩
  have hx : x ≠ 0 := fun h => polytabloid_ne_zero t (congrArg Subtype.val h)
  constructor
  · rintro ⟨f,hf⟩
    let := specht_irreducible t
    have fi : Function.Injective f :=
      (Representation.IsIrreducible.injective_or_eq_zero (W:=S.toSubmodule) f).resolve_right hf
    let Z : WordSpace n e := (f x).val
    have hZ : Z ≠ 0 := fun he => hx (fi ((Subtype.ext he).trans (map_zero f).symm))
    obtain ⟨u,v,huv⟩ := detect_compressed a p A hA Z (f x).property hZ
    let T := (subrepInclusion S).comp (f.comp P)
    have H : P (polytabloid t) = x := (subrepSelfDual U hs).symm_apply_apply x
    have ht : dotProduct (T (polytabloid t)) (A (signedPair p u v)) ≠ 0 := by
      change dotProduct (f (P (polytabloid t))).val _ ≠ 0
      rw [H]; exact huv
    obtain ⟨L,hL⟩ := wordMap_detects_intertwiner T _ _ ht
    exact ⟨u,v,L,hL⟩
  · rintro ⟨u,v,L,hL⟩
    let q := A (signedPair p u v)
    have hq : star q = q := (hA _).trans (congrArg A (signedPair_real p u v))
    obtain ⟨f,hf⟩ := hom_to_cyclic_of_pair L U x q hq hL
    let B := cyclic (wordRep n e) q
    have hB : B ≤ S := (cyclic_le _ _ _).mpr (signedPair_compressed_mem a u v p A)
    let inc : Representation.IntertwiningMap B.toRepresentation S.toRepresentation := {
      toLinearMap := Submodule.inclusion hB
      isIntertwining' := fun _ => rfl }
    refine ⟨inc.comp f,?_⟩
    intro he; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext
    intro y; apply Subtype.ext
    exact congrArg (fun m : Representation.IntertwiningMap (spechtRep t) S.toRepresentation => (m y).val) he

#print axioms compressed_iff_contraction
end
end KiwiLean.S0047.Contraction
