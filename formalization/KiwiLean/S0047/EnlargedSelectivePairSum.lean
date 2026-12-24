import KiwiLean.S0047.EnlargedColumnSumMask
import KiwiLean.S0047.EnlargedAdjPortNeighbor
/-! Projecting to a specified set of pair sums does not alter any coefficient
whose output lies in that set, even after changing the common alphabet.
An entire column-length word orbit can therefore be tested. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl
open scoped TensorProduct

lemma on_output_single {n d D e:ℕ} (h:d≤D) (I:Set ℕ) (u:Fin n→Fin (d*d))
    (v:Fin n→Fin e) (hv:∀i,(v i).val+1∈I):
    pairSumMap n D e (maskAlphabet h (fun i=>Balance.output i∈I) (Pi.single u 1)) v
      =pairSumMap n d e (Pi.single u 1) v:=by
  classical
  let f:=pairLetterMap (Fin.castLE h) (Fin.castLE h)
  change pairSumMap n D e (wordMask (n:=n) (fun i:Fin (D*D)=>Balance.output (d:=D) (e:=D) i∈I) (letterLift (n:=n) f (Pi.single u 1))) v=_
  rw [letterLift_single]
  change pairSumMap n D e (coordinateProjection (fun w:Fin n→Fin (D*D)=>∀i,Balance.output (d:=D) (e:=D) (w i)∈I) (Pi.single (f ∘ u) 1)) v=_
  rw [coordinateProjection_single]
  by_cases ok:∀i,Balance.output ((f ∘ u) i) ∈ I
  · rw [ite_eq_left ok,pairSumMap_single_word,pairSumMap_single_word]
    simp only [f,pairLetterMap,Function.comp_apply,Equiv.symm_apply_apply,Fin.val_castLE]
  · rw [ite_eq_right ok,map_zero,Pi.zero_apply,pairSumMap_single_word]
    symm;apply ite_eq_right;intro eq;apply ok;intro i
    simpa only [Balance.output,f,pairLetterMap,Function.comp_apply,Equiv.symm_apply_apply,Fin.val_castLE,eq i] using hv i

theorem on_output {n d D e:ℕ} (h:d≤D) (I:Set ℕ) (x:WordSpace n (d*d))
    (v:Fin n→Fin e) (hv:∀i,(v i).val+1∈I):
    pairSumMap n D e (maskAlphabet h (fun i=>Balance.output i∈I) x) v=pairSumMap n d e x v:=by
  have E:x=∑w,x w • (Pi.single w 1:WordSpace n (d*d)):=by funext w;simp [Pi.single_apply]
  conv_lhs=>rw [E]
  conv_rhs=>rw [E]
  simp only [map_sum,map_smul,Finset.sum_apply,Pi.smul_apply,on_output_single h I _ v hv]

theorem on_output_orbit {n d D e:ℕ} (h:d≤D) (I:Set ℕ) (x:WordSpace n (d*d))
    (t:Fin n→Fin e) (ht:∀i,(t i).val+1∈I):
    orbitProjection t (pairSumMap n D e (maskAlphabet h (fun i=>Balance.output i∈I) x))
      =orbitProjection t (pairSumMap n d e x):=by
  classical
  funext v
  change coordinateProjection _ _ v=coordinateProjection _ _ v
  rw [coordinateProjection_apply,coordinateProjection_apply]
  split <;> rename_i H
  · obtain ⟨g,rfl⟩:=H
    exact on_output h I x _ (fun i=>ht (g i))
  · rfl
#print axioms on_output_orbit
end
end KiwiLean.S0047.Contraction

