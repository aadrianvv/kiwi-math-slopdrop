import KiwiLean.S0047.EnlargedMarkedFactor
import KiwiLean.S0047.ProjectedWordMask
import KiwiLean.S0047.BandSignProjection

/-! The upstream marked cut uses one alphabet for rows of the transpose and one for
columns of the original. The actual enlarged diagram is self-conjugate: align these
two alphabets, retain the physical tensor exchange and lift the marked products
back to the symmetric/exterior square of the *same* tableau. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.UniversalTensorSquare Contraction Cut
open scoped TensorProduct

def align {n a d:ℕ} (h:a=d) (x:WordSpace n (a*d)):WordSpace n (d*d):= h ▸ x

lemma align_product {n k l a d:ℕ} (h:a=d) (e:Fin n ≃ Fin k ⊕ Fin l)
    (x:WordSpace k (a*d)) (y:WordSpace l (a*d)):
    align h (positionProduct e x y)=positionProduct e (align h x) (align h y):=by
  subst a;rfl

lemma align_mark {n a d:ℕ} (h:a=d) (Q:ℕ→Prop) (x:WordSpace n (a*d)):
    align h (sameMarkProjection _ _ _ Q x)=sameMarkProjection _ _ _ Q (align h x):=by
  subst a;rfl

lemma align_tensor {n:ℕ} {α β:YoungDiagram} (h:β=α) (u:Tableau n β) (v:Tableau n α):
    align (congrArg (fun γ:YoungDiagram=>γ.colLen 0) h)
      (wordTensor _ _ _ (polytabloid u ⊗ₜ[ℂ] polytabloid v))=rawPair (h ▸ u) v:=by subst β;rfl

lemma marked_flip {n d:ℕ} (Q:ℕ→Prop) (x:WordSpace n (d*d)):
    KiwiLean.S0047.pairFlip _ _ (sameMarkProjection _ _ _ Q x)=
       sameMarkProjection _ _ _ Q (KiwiLean.S0047.pairFlip _ _ x):=by
  classical
  funext w
  have E:(∀i,Q (splitLeft (swapWord w) i).val ↔ Q (splitRight (swapWord w) i).val) ↔
      (∀i,Q (splitLeft w i).val ↔ Q (splitRight w i).val):=by
    simp only [swapWord,splitLeft_merge,splitRight_merge]
    exact ⟨fun h i=>(h i).symm,fun h i=>(h i).symm⟩
  change (if (∀i,Q (splitLeft (swapWord w) i).val ↔ Q (splitRight (swapWord w) i).val)
    then x (swapWord w) else 0) = (if (∀i,Q (splitLeft w i).val ↔ Q (splitRight w i).val)
    then x (swapWord w) else 0)
  by_cases W : ∀ i,Q (splitLeft w i).val ↔ Q (splitRight w i).val
  · simp only [ite_eq_left W,ite_eq_left (E.mpr W)]
  · simp only [ite_eq_right W,ite_eq_right (fun H=>W (E.mp H))]

theorem signed_product_range {n k l:ℕ} {α:YoungDiagram} (a u v:Tableau n α)
    (Q:ℕ→Prop) (e:Fin n ≃ Fin k ⊕ Fin l)
    (x:WordSpace k (α.colLen 0*α.colLen 0)) (y:WordSpace l (α.colLen 0*α.colLen 0))
    (fact:sameMarkProjection _ _ _ Q (rawPair u v)=positionProduct e x y)
    (p q:Bool) (z:WordSpace k (α.colLen 0*α.colLen 0))
    (hz:z∈cyclic (wordRep _ _) x) (he:KiwiLean.S0047.pairFlip _ _ z=flipSign ℂ p • z):
    cyclic (wordRep _ _) (positionProduct e z (sectorProj _ _ q y))≤
      (compressedMap a (p==q) (sameMarkProjection _ _ _ Q)).range:=by
  let A:=sameMarkProjection n (α.colLen 0) (α.colLen 0) Q
  let U:=(compressedMap a (p==q) A).range
  let w:=A (rawPair u v)
  have initial:sectorProj _ _ (p==q) w ∈ U:=by
    have H:=signedPair_compressed_mem a u v (p==q) A
    change A (rawPair u v+flipSign ℂ (p==q) • rawPair v u)∈U at H
    simpa only [w,A,sectorProj_apply,marked_flip,pairFlip_raw,map_add,map_smul] using H
  have sub:positionProduct e z y∈cyclic (wordRep _ _) w:=by
    change _∈cyclic _ (sameMarkProjection _ _ _ Q (rawPair u v))
    rw [fact]
    exact product_mem_cyclic e x y z y hz (mem_cyclic _ _)
  have hit:=intertwiner_cyclic_mem (sectorProj _ _ (p==q)) w _ sub
  rw [sectorProj_product _ _ _ _ _ he] at hit
  apply (cyclic_le _ _ _).mpr
  exact (cyclic_le _ _ _).mpr initial hit

abbrev eqHeight (M b δ:ℕ): (candidate M b δ).transpose.colLen 0=(candidate M b δ).colLen 0:=
  congrArg (fun α:YoungDiagram=>α.colLen 0) (candidate_transpose M b δ)

theorem marked_signed_factor {n M b δ:ℕ} (hm:4≤M) (t:Tableau n (candidate M b δ))
    (p q:Bool) (z:WordSpace (staircase (M-2)).card ((candidate M b δ).colLen 0*(candidate M b δ).colLen 0))
    (hz:z∈cyclic (wordRep _ _) (align (eqHeight M b δ) (candidateHighWord M b δ hm)))
    (he:KiwiLean.S0047.pairFlip _ _ z=flipSign ℂ p • z):
    cyclic (wordRep _ _) (positionProduct (candidateCutPositions t) z
      (sectorProj _ _ q (align (eqHeight M b δ) (candidateBandWord hm t))))≤
      (compressedMap t (p==q) (sameMarkProjection _ _ _ (candidateMark M b))).range:=by
  have H:=congrArg (align (eqHeight M b δ)) (candidate_cut_factor hm t)
  rw [align_mark,align_product] at H
  unfold rowColumnWord at H
  rw [align_tensor (candidate_transpose M b δ)] at H
  exact signed_product_range t _ t _ _ _ _ H p q z hz he

#print axioms marked_signed_factor
end
end KiwiLean.S0047.Marked
