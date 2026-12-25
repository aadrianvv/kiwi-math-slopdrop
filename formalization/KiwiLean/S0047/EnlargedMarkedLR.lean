import KiwiLean.S0047.EnlargedMarkedOccurrences
import KiwiLean.S0047.ProjectedAmbient
/-! True columnwise LR induction on the literal marked triangle and its complementary
positions. The band needs an ordinary constituent only; the two smaller cyclic
signs yield both physical signed multiplicities on the enlarged source. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.UniversalTensorSquare Cut Representation ColumnLR Contraction
open scoped TensorProduct Classical

lemma product_reindex {n k r d:ℕ} (e e':Fin n ≃ Fin k ⊕ Fin r)
    (v:WordSpace k d) (w:WordSpace r d) (S:Subrepresentation (wordRep n d))
    (h:positionProduct e v w ∈ S):positionProduct e' v w ∈S:=by
  let g:=e.trans e'.symm
  have E:wordRep n d g (positionProduct e v w)=positionProduct e' v w:=by
    funext a
    change v (leftWord e (a ∘ g))*w (rightWord e (a ∘ g)) = v (leftWord e' a)*w (rightWord e' a)
    congr 1 <;> apply congrArg
    · funext i; simp [leftWord,g]
    · funext i; simp [rightWord,g]
  exact E ▸ S.apply_mem_toSubmodule g h

lemma relative_column {n k r d:ℕ} (e:Fin n ≃ Fin k ⊕ Fin r)
    (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition n) (L:List (ℕ×ℕ))
    (A:YoungDiagram.ofPartition a=inn L) (B:YoungDiagram.ofPartition b=wt L) (Z:YoungDiagram.ofPartition z=out L)
    (u:IntertwiningMap (spechtRep (partitionTableau a)) (wordRep k d))
    (v:IntertwiningMap (spechtRep (partitionTableau b)) (wordRep r d))
    (hu:u≠0) (hv:v≠0) (q:Fin d→Bool)
    (left:∀x w,u x w≠0→∀i,q (w i)=true) (right:∀y w,v y w≠0→∀i,q (w i)=false)
    (S:Subrepresentation (wordRep n d)) (pure:∀ x y,positionProduct e (u x) (v y)∈S):
    ∃f:IntertwiningMap (spechtRep (partitionTableau z)) S.toRepresentation,f≠0:=by
  have E:n=k+r:=by simpa using Fintype.card_congr e
  subst n
  exact column_sector a b z L A B Z u v hu hv q left right S
    (fun x y=>product_reindex e (splitEquiv k r) _ _ _ (pure x y))

theorem marked_column_signed {n M b δ:ℕ} (hm:4≤M) (t:Tableau n (candidate M b δ))
    (a:Nat.Partition (staircase (M-2)).card) (c:Nat.Partition (candidateBandSize t))
    (z:Nat.Partition n) (L:List (ℕ×ℕ))
    (A:YoungDiagram.ofPartition a=inn L) (B:YoungDiagram.ofPartition c=wt L) (Z:YoungDiagram.ofPartition z=out L)
    (high:∀p,HasSignedCyclic (partitionTableau a) p)
    (band:∃f:IntertwiningMap (spechtRep (partitionTableau c))
      (cyclic (wordRep _ _) (candidateBandWord hm t)).toRepresentation,f≠0):
    ∀p,0<signedMultiplicity t (partitionTableau z) p:=by
  classical
  obtain ⟨F,nF⟩:=band
  obtain ⟨q,g,ng,hg⟩:=signed_band_map (eqHeight M b δ) _ _ F nF
  let E:=candidateCutPositions t
  let P:=markLetter M b ((candidate M b δ).colLen 0)
  have left (p:Bool):0<signedMultiplicity t (partitionTableau z) (p==q):=by
    obtain ⟨f,nf,H⟩:=signed_high_map (b:=b) (δ:=δ) hm (partitionTableau a) p (high p)
    apply CompressedOccurrence.ambient (A:=sameMarkProjection _ _ _ (candidateMark M b))
    apply relative_column E a c z L A B Z f g nf ng (fun i=>decide (P i))
    · intro x w nx i
      exact decide_eq_true_eq.mpr ((alphabetSub_iff P _).mp
        (cyclic_alphabet P _ (high_letters hm) _ (H x).1) w nx i)
    · intro y w ny i
      exact decide_eq_false_iff_not.mpr ((alphabetSub_iff (fun z=>¬P z) _).mp
        (cyclic_alphabet _ _ (band_sector_letters hm t q) _ (hg y)) w ny i)
    · intro x y
      apply marked_signed_factor hm t p q (f x) (H x).1 (H x).2
      exact product_mem_cyclic E (f x) _ (f x) (g y) (mem_cyclic _ _) (hg y)
  intro p
  have H:=left (p==q)
  cases q <;> cases p <;> exact H

#print axioms marked_column_signed
end
end KiwiLean.S0047.Marked
