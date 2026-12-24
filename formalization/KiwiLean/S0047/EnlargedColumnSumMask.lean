import KiwiLean.S0047.EnlargedBottomArmMask
import OAI.RepresentationTheory.UniversalSquare.Specht.RepeatedColumns

/-! Pair-sum coordinates below k factor through the *actual* triangular
pair-letter projection even when that projection is not injective. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

lemma pairSumMap_single_word {n d e:ℕ} (u:Fin n→Fin (d*d)) (v:Fin n→Fin e) :
  pairSumMap n d e (Pi.single u 1) v=
    if ∀i,(finProdFinEquiv.symm (u i)).1.val+(finProdFinEquiv.symm (u i)).2.val=(v i).val then 1 else 0 :=by
  conv_lhs=>rw [←merge_split u]
  exact pairSumMap_single (splitLeft u) (splitRight u) v

lemma masked_pair_sum_single {n d D k e:ℕ} (h:d≤D) (he:e≤k) (u:Fin n→Fin (d*d)) :
  pairSumMap n D e (maskAlphabet h (bottomLetters k D) (Pi.single u 1))=
    pairSumMap n d e (Pi.single u 1):=by
  classical
  let f:=pairLetterMap (Fin.castLE h) (Fin.castLE h)
  change pairSumMap n D e (wordMask _ (letterLift f (Pi.single u 1)))=_
  rw [letterLift_single]
  change pairSumMap n D e (coordinateProjection _ (Pi.single (f ∘ u) 1))=_
  rw [coordinateProjection_single];funext v
  by_cases ok:∀i,bottomLetters k D ((f ∘ u) i)
  · rw [ite_eq_left ok,pairSumMap_single_word,pairSumMap_single_word]
    simp only [f,pairLetterMap,Function.comp_apply,Equiv.symm_apply_apply,Fin.val_castLE]
  · rw [ite_eq_right ok,map_zero,Pi.zero_apply,pairSumMap_single_word]
    symm;apply ite_eq_right;intro eq;apply ok;intro i
    simp only [bottomLetters,f,pairLetterMap,Function.comp_apply,Equiv.symm_apply_apply,Fin.val_castLE]
    have hi:=eq i;have hv:=(v i).isLt;omega

theorem masked_pair_sum {n d D k e:ℕ} (h:d≤D) (he:e≤k) (v:WordSpace n (d*d)) :
  pairSumMap n D e (maskAlphabet h (bottomLetters k D) v)=pairSumMap n d e v :=by
  have E:v=∑w,v w • (Pi.single w 1:WordSpace n (d*d)):=by funext w;simp [Pi.single_apply]
  conv_lhs=>rw [E]
  conv_rhs=>rw [E]
  simp only [map_sum,map_smul,masked_pair_sum_single h he]

#print axioms masked_pair_sum
end
end KiwiLean.S0047.Contraction
