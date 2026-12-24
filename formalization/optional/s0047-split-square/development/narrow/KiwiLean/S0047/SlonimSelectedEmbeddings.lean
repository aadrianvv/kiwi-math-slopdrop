import KiwiLean.S0047.SlonimSelectedInvariance
import KiwiLean.S0047.BandSignProjection
import Mathlib.Algebra.Module.NatInt
/-! Both projections are genuine injective intertwiners on the selected subrepresentation. -/
namespace KiwiLean.S0047.Slonim
noncomputable section
open OAI.Saxl Cut

instance selectedAddCommGroup (m j : ℕ) : AddCommGroup (selectedRep m j).toSubmodule := Module.addCommMonoidToAddCommGroup ℂ

def selectedIntoCyclic (m j : ℕ) : Representation.IntertwiningMap
    (signTwist (selectedRep m j).toRepresentation) (staircaseCyclic m).toRepresentation :=
  (embedding m).comp (signTwistMap (subrepInclusion (selectedRep m j)))

def selectedEmbedding (m j : ℕ) (p : Bool) : Representation.IntertwiningMap
    (signTwist (selectedRep m j).toRepresentation) (signedCyclic m p).toRepresentation := by
  let E := selectedIntoCyclic m j
  let F := (sectorProj _ _ p).comp ((subrepInclusion (staircaseCyclic m)).comp E)
  have hf (x) : F x∈(signedCyclic m p).toSubmodule := by
    let y := E x
    exact ⟨(staircaseCyclic m).toSubmodule.add_mem y.property ((staircaseCyclic m).toSubmodule.smul_mem _ (pairFlip_mem_cyclic m y.property)),Module.End.mem_eigenspace_iff.mpr (sectorProj_eigen p y.val)⟩
  exact { toLinearMap := F.toLinearMap.codRestrict _ hf
          isIntertwining' := fun g => by apply LinearMap.ext; intro x; apply Subtype.ext; exact LinearMap.congr_fun (F.isIntertwining' g) x }

theorem selectedEmbedding_injective (m j : ℕ) (p : Bool) : Function.Injective (selectedEmbedding m j p) := by
  apply (selectedEmbedding m j p).toLinearMap.ker_eq_bot.mp
  apply (Submodule.eq_bot_iff _).mpr; intro x hx
  change selectedEmbedding m j p x=0 at hx
  let z := (embedding m x.val).val
  have E : z+flipSign ℂ p • pairFlip _ _ z=0 := congrArg Subtype.val hx
  have H := congrArg (fun y=>dotProduct y (star z)) E
  have ho : dotProduct (pairFlip _ _ z) (star z)=0 := selected_orthogonal x.val x.val x.property x.property
  let : PartialOrder ℂ := RCLike.toPartialOrder
  let : StarOrderedRing ℂ := RCLike.toStarOrderedRing
  have hz : z=0 := dotProduct_self_star_eq_zero.mp (by simpa only [add_dotProduct,smul_dotProduct,ho,smul_zero,add_zero,zero_dotProduct] using H)
  apply Subtype.ext; apply embedding_injective m
  exact (Subtype.ext hz).trans (map_zero (embedding m)).symm

#print axioms selectedEmbedding_injective
end
end KiwiLean.S0047.Slonim
