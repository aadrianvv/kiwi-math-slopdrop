import KiwiLean.S0047.EnlargedRawSignedSpan
import KiwiLean.S0047.ProjectedPacketRealization
/-! Raw horizontal product of *arbitrary* vectors in two physical signed
Specht images, inside the actual appended Specht image with multiplied sign.
The outside alphabet may be shared; there is no support-separation premise. -/
namespace KiwiLean.S0047.Contraction
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.Saxl.FlagColumns
open scoped TensorProduct

def rawAlphabet {n d D:ℕ} (h:d≤D):Representation.IntertwiningMap (wordRep n (d*d)) (wordRep n (D*D)):=
  letterLift (pairLetterMap (Fin.castLE h) (Fin.castLE h))

lemma raw_lifted_pair {n D:ℕ} {a:YoungDiagram} (h:a.colLen 0≤D) (p:Bool) (u v:Tableau n a):
    rawAlphabet h (signedPair p u v)=signedWords p (letterLift (Fin.castLE h) (polytabloid u))
       (letterLift (Fin.castLE h) (polytabloid v)):=by
  simp only [rawAlphabet,signedPair,rawPair,map_add,map_smul,letterLift_wordTensor,signedWords]

private def fixLeft {k r d:ℕ} (x:WordSpace k d):WordSpace r d→ₗ[ℂ]WordSpace (k+r) d :=
  (positionTensor finSumFinEquiv.symm).toLinearMap.comp (TensorProduct.mk ℂ _ _ x)

private def fixRight {k r d:ℕ} (y:WordSpace r d):WordSpace k d→ₗ[ℂ]WordSpace (k+r) d :=
  (positionTensor finSumFinEquiv.symm).toLinearMap.comp ((TensorProduct.mk ℂ _ _).flip y)

private lemma fixL {k r d:ℕ} (x:WordSpace k d) (y:WordSpace r d):fixLeft x y=positionProduct finSumFinEquiv.symm x y:=
  positionTensor_tmul _ _ _
private lemma fixR {k r d:ℕ} (x:WordSpace k d) (y:WordSpace r d):fixRight y x=positionProduct finSumFinEquiv.symm x y:=
  positionTensor_tmul _ _ _

theorem raw_signed_horizontal {k r D:ℕ} (rs ss:List ℕ)
    (a:Tableau k (columnShape rs)) (b:Tableau r (columnShape ss))
    (c:Tableau (k+r) (columnShape (rs++ss))) (p q:Bool)
    (h:(columnShape rs).colLen 0≤D) (j:(columnShape ss).colLen 0≤D)
    (l:(columnShape (rs++ss)).colLen 0≤D) (x:WordSpace k (D*D)) (y:WordSpace r (D*D))
    (hx:x∈(compressedMap a p (rawAlphabet h)).range) (hy:y∈(compressedMap b q (rawAlphabet j)).range):
    positionProduct finSumFinEquiv.symm x y∈(compressedMap c (p==q) (rawAlphabet l)).range:=by
  let S:=(compressedMap c (p==q) (rawAlphabet l)).range
  rw [←fixR]
  apply signed_image_induction a p _ (fixRight y) S.toSubmodule _ hx
  intro u v
  rw [fixR,←fixL]
  apply signed_image_induction b q _ _ S.toSubmodule _ hy
  intro t t'
  rw [fixL,raw_lifted_pair,raw_lifted_pair,signedWords_product]
  obtain ⟨i,hi⟩:=tableau_positioned rs u h
  obtain ⟨j',hj⟩:=tableau_positioned rs v h
  obtain ⟨i',hi'⟩:=tableau_positioned ss t j
  obtain ⟨k',hk⟩:=tableau_positioned ss t' j
  rw [←hi,←hj,←hi',←hk]
  have lift (I:Fin k≃Fin rs.sum) (J:Fin r≃Fin ss.sum):
      ∃u':Tableau (k+r) (columnShape (rs++ss)),positionProduct finSumFinEquiv.symm
        (positioned rs I (standard D)) (positioned ss J (standard D))=letterLift (Fin.castLE l) (polytabloid u'):=by
    obtain ⟨E,hE⟩:=positioned_append rs ss I J (standard D)
    exact ⟨E.trans (standardTableau _),hE.symm.trans (positioned_standard _ E l)⟩
  obtain ⟨xt,hxt⟩:=lift i i'
  obtain ⟨yt,hyt⟩:=lift j' k'
  obtain ⟨xt',hxt'⟩:=lift i k'
  obtain ⟨yt',hyt'⟩:=lift j' i'
  rw [hxt,hyt,hxt',hyt',←raw_lifted_pair,←raw_lifted_pair]
  exact S.toSubmodule.add_mem (signedPair_compressed_mem c xt yt _ _)
      (S.toSubmodule.smul_mem _ (signedPair_compressed_mem c xt' yt' _ _))

#print axioms raw_signed_horizontal
end
end KiwiLean.S0047.Contraction
