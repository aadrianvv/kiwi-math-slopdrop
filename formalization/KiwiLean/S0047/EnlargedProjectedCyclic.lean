import KiwiLean.S0047.EnlargedDoubleTwist
import KiwiLean.S0047.EnlargedBottomArmMask
import KiwiLean.S0047.CyclicOrthogonality
import OAI.RepresentationTheory.Saxl.DominatedSupport

/-! No assumption that the generator itself is fixed by the triangular mask:
its *dual evaluation* after a simultaneous sign twist is sufficient. -/
namespace KiwiLean.S0047.BottomDetect
noncomputable section
open OAI.Saxl KiwiLean.S0047.Contraction
open scoped TensorProduct

lemma cyclic_separates {n d:ℕ} (u x:WordSpace n d) (real:star u=u)
    (hx:x∈cyclic (wordRep n d) u) (ann:∀g:Equiv.Perm (Fin n),dotProduct (wordRep n d g x) u=0) :
    x=0:=by
  have allv:∀v∈(cyclic (wordRep n d) u).toSubmodule,dotProduct x v=0:=by
    intro v hv
    induction hv using Submodule.span_induction with
    | mem v h=>obtain ⟨g,rfl⟩:=h;have M:=wordPair_move g⁻¹ x u;rw [inv_inv] at M;exact M.symm.trans (ann g⁻¹)
    | zero=>exact dotProduct_zero _
    | add a b _ _ ha hb=>rw [dotProduct_add,ha,hb,add_zero]
    | smul a b _ hb=>rw [dotProduct_smul,hb,smul_zero]
  let : PartialOrder ℂ:=RCLike.toPartialOrder
  let : StarOrderedRing ℂ:=RCLike.toStarOrderedRing
  exact dotProduct_self_star_eq_zero.mp (allv _ (cyclic_star u real hx))

lemma letter_mask_test {n d D:ℕ} (h:d≤D) (H:Fin (D*D)→Prop)
    (x:WordSpace n (d*d)) (w:Fin n→Fin (d*d))
    (ok:∀i,H (pairLetterMap (Fin.castLE h) (Fin.castLE h) (w i))) :
    maskAlphabet h H x (pairLetterMap (Fin.castLE h) (Fin.castLE h) ∘ w)=x w:=by
  classical
  let F:=pairLetterMap (Fin.castLE h) (Fin.castLE h)
  change coordinateProjection (fun w:Fin n→Fin (D*D)=>∀i,H (w i)) (letterLift F x) (F ∘ w)=_
  rw [coordinateProjection_apply]
  split_ifs with hF
  · exact letterLift_eval F (pairLetterMap_injective _ _ (Fin.castLE_injective _) (Fin.castLE_injective _)) x w
  · exact False.elim (hF ok)

lemma admissible_triangle {m D k:ℕ} (h:(staircase m).colLen 0≤D) (hm:m≤k) :
    ∀i,bottomLetters k D (pairLetterMap (Fin.castLE h) (Fin.castLE h) (admissibleWord m i)):=by
  intro i
  have K:=mem_staircase.mp ((stairTableau m) i).property
  simp only [bottomLetters,pairLetterMap,admissibleWord,mergeWords,Equiv.symm_apply_apply,Fin.val_castLE]
  change ((stairTableau m) i).val.1+((stairTableau m) i).val.2+1≤k
  exact Nat.le_trans K hm

lemma word_original (m:ℕ) (p:Bool) (x:(signedCyclic m p).toSubmodule):
    spechtTensorMap (stairTableau m) (stairTableau m) (signedCyclicEmbedding m p x).val=x.val:=by
  have E:spechtTensorMap (stairTableau m) (stairTableau m)=staircaseTensorMap m:=by unfold spechtTensorMap staircaseTensorMap;rfl
  rw [E]
  exact wordEmbedding_lift m ⟨x.val,x.property.1⟩

/-- All signed constituents of the genuine cyclic staircase survive the genuine
bottom mask on the full Specht-square. No degree, height, or shape exceptions
beyond those already present in the input cyclic occurrence. -/
theorem compressed_cyclic {m D k:ℕ} {μ:YoungDiagram} (h:(staircase m).colLen 0≤D) (hm:m≤k)
    (t:Tableau (staircase m).card μ) (p:Bool) (C:HasSignedCyclic t p):
    CompressedOccurrence (stairTableau m) t p (maskAlphabet h (bottomLetters k D)):=by
  let a:=stairTableau m
  let A:=maskAlphabet (n:=(staircase m).card) h (bottomLetters k D)
  let J:=actualSignTwist (staircase_transpose m) a
  let M:=compressedMap a p A
  let E:=signedCyclicEmbedding m p
  let B:=sectorTwist (spechtRep a) J p
  let R : Representation.IntertwiningMap (signedSquare (spechtRep a) p).toRepresentation M.range.toRepresentation := {
    toLinearMap:=M.toLinearMap.rangeRestrict
    isIntertwining' g:=by apply LinearMap.ext;intro x;apply Subtype.ext;exact LinearMap.congr_fun (M.isIntertwining' g) x }
  let G:=R.comp (B.comp E)
  obtain ⟨c,hc,F⟩:=matching_coefficient m J
  obtain ⟨f,hf⟩:=C
  refine ⟨G.comp f,?_⟩
  intro hn;apply hf;apply Representation.IntertwiningMap.ext;apply LinearMap.ext;intro y;apply Subtype.ext
  change (f y).val=0
  apply cyclic_separates (staircaseWord m) _ (polytabloidTensor_real _ _) (f y).property.1
  intro g
  let z:=f (spechtRep t g y)
  have he: G z=0:=DFunLike.congr_fun hn (spechtRep t g y)
  have eword:A (spechtTensorMap a a (doubleTwist (spechtRep a) J (E z).val))=0:=congrArg Subtype.val he
  let w:=admissibleWord m;let L:=pairLetterMap (Fin.castLE h) (Fin.castLE h)
  have zero:=congrFun eword (L ∘ w)
  change maskAlphabet h (bottomLetters k D) _ (L ∘ w)=0 at zero
  rw [letter_mask_test h _ _ w (admissible_triangle h hm)] at zero
  have D':dotProduct (spechtTensorMap a a (E z).val) (staircaseWord m)=0:=
    (mul_eq_zero.mp ((F (E z).val).symm.trans zero)).resolve_left hc
  change dotProduct (spechtTensorMap (stairTableau m) (stairTableau m) (signedCyclicEmbedding m p z).val) _=0 at D'
  rw [word_original] at D'
  have tmove:z.val=wordRep _ _ g (f y).val:=congrArg Subtype.val (LinearMap.congr_fun (f.isIntertwining' g) y)
  rw [tmove] at D';exact D'

#print axioms compressed_cyclic
end
end KiwiLean.S0047.BottomDetect
