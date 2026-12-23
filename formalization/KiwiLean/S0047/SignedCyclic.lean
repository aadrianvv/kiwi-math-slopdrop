import OAI.RepresentationTheory.Saxl.CyclicTensor
import KiwiLean.S0047.CyclicFlip
import KiwiLean.S0047.SignedSpecht

/-! From the two physical signed cyclic word sectors into the actual symmetric/exterior
Specht square. The embedding uses exactly the word tensor and the same coefficient flip. -/
namespace KiwiLean.S0047
noncomputable section
open OAI.Saxl
open scoped TensorProduct

private lemma apply_lift {G X Y : Type*} [Group G] [AddCommGroup X] [Module ℂ X]
    [AddCommGroup Y] [Module ℂ Y] {ρ : Representation ℂ G X} {σ : Representation ℂ G Y}
    (f : Representation.IntertwiningMap ρ σ) (hf : Function.Injective f)
    (S : Subrepresentation σ) (hS : S ≤ f.range) (z : S.toSubmodule) :
    f (intertwiningLiftSubrep f hf S hS z) = z.val := by
  let E := intertwiningRangeEquiv f hf
  let y : f.range := ⟨z.val,hS z.property⟩
  unfold intertwiningLiftSubrep
  exact congrArg (fun w : f.range => (w : Y)) (E.apply_symm_apply y)

lemma wordEmbedding_lift (m : ℕ) (z : (staircaseCyclic m).toSubmodule) :
    staircaseTensorMap m (staircaseToTensor m z) = z.val := by
  unfold staircaseToTensor
  exact @apply_lift (Equiv.Perm (Fin (staircase m).card))
    (Specht (stairTableau m) ⊗[ℂ] Specht (stairTableau m))
    (WordSpace (staircase m).card ((staircase m).colLen 0 * (staircase m).colLen 0))
    _ _ _ _ _
    ((spechtRep (stairTableau m)).tprod (spechtRep (stairTableau m)))
    (wordRep (staircase m).card ((staircase m).colLen 0 * (staircase m).colLen 0))
    (staircaseTensorMap m) (staircaseTensorMap_injective m)
    (staircaseCyclic m) (staircaseCyclic_le_tensorRange m) z

/-- The subrepresentation of the actual cyclic orbit with the specified exchange eigenvalue. -/
def signedCyclic (m : ℕ) (p : Bool) : Subrepresentation
    (wordRep (staircase m).card ((staircase m).colLen 0 * (staircase m).colLen 0)) where
  toSubmodule := (staircaseCyclic m).toSubmodule ⊓
    Module.End.eigenspace (pairFlip _ _).toLinearMap (flipSign ℂ p)
  apply_mem_toSubmodule g x hx := by
    change _ ∈ (staircaseCyclic m).toSubmodule ⊓ _ at hx ⊢
    refine ⟨(staircaseCyclic m).apply_mem_toSubmodule g hx.1,?_⟩
    apply Module.End.mem_eigenspace_iff.mpr
    have he := Module.End.mem_eigenspace_iff.mp hx.2
    exact (LinearMap.congr_fun ((pairFlip _ _).isIntertwining' g) x).trans
      ((congrArg (wordRep _ _ g) he).trans (map_smul _ _ _))

private def includeSigned (m : ℕ) (p : Bool) : Representation.IntertwiningMap
    (signedCyclic m p).toRepresentation (staircaseCyclic m).toRepresentation where
  toLinearMap := Submodule.inclusion (inf_le_left (a := (staircaseCyclic m).toSubmodule) (b := _))
  isIntertwining' _ := rfl

/-- The literal cyclic ±-sector injects equivariantly into the corresponding Specht-square
±-sector. Hence no assertion of double ambient support is used to infer cyclic support. -/
def signedCyclicEmbedding (m : ℕ) (p : Bool) : Representation.IntertwiningMap
    (signedCyclic m p).toRepresentation (signedSquare (spechtRep (stairTableau m)) p).toRepresentation := by
  let f := (staircaseToTensor m).comp (includeSigned m p)
  let E := signedSquare (spechtRep (stairTableau m)) p
  have hf (x : (signedCyclic m p).toSubmodule) : f x ∈ E.toSubmodule := by
    change _ ∈ Module.End.eigenspace _ _
    rw [Module.End.mem_eigenspace_iff]
    apply staircaseTensorMap_injective m
    change staircaseTensorMap m (TensorProduct.comm ℂ _ _ (f x)) =
      staircaseTensorMap m (flipSign ℂ p • f x)
    rw [← pairFlip_staircaseTensorMap, map_smul]
    have hx : staircaseTensorMap m (f x) = x.val := wordEmbedding_lift m _
    rw [hx]
    exact Module.End.mem_eigenspace_iff.mp x.property.2
  exact { toLinearMap := f.toLinearMap.codRestrict E.toSubmodule hf
          isIntertwining' := fun g => by
            apply LinearMap.ext; intro x; apply Subtype.ext; exact LinearMap.congr_fun (f.isIntertwining' g) x }

lemma signedCyclicEmbedding_injective (m : ℕ) (p : Bool) :
    Function.Injective (signedCyclicEmbedding m p) := by
  intro x y he
  apply Subtype.ext
  have h := congrArg Subtype.val he
  change staircaseToTensor m (includeSigned m p x) = staircaseToTensor m (includeSigned m p y) at h
  exact congrArg (fun w : (staircaseCyclic m).toSubmodule => w.val) (staircaseToTensor_injective m h)

/-- A nonzero hom into the signed cyclic word sector is sufficient for the actual signed
multiplicity in the Specht tensor square of the *same* staircase. -/
theorem signedMultiplicity_of_cyclic {m : ℕ} {μ : YoungDiagram}
    (t : Tableau (staircase m).card μ) (p : Bool)
    (f : Representation.IntertwiningMap (spechtRep t) (signedCyclic m p).toRepresentation) (hf : f ≠ 0) :
    0 < signedMultiplicity (stairTableau m) t p := by
  apply (signedMultiplicity_pos_iff _ _ _).mpr
  refine ⟨(signedCyclicEmbedding m p).comp f,?_⟩
  intro hz; apply hf; apply Representation.IntertwiningMap.ext; apply LinearMap.ext; intro v
  apply signedCyclicEmbedding_injective m p
  have hv := DFunLike.congr_fun hz v
  change signedCyclicEmbedding m p (f v) = 0 at hv
  exact hv.trans (map_zero (signedCyclicEmbedding m p)).symm

#print axioms signedCyclicEmbedding_injective
#print axioms signedMultiplicity_of_cyclic
end
end KiwiLean.S0047
