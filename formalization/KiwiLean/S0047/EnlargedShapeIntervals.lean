import KiwiLean.S0047.EnlargedPhysicalIntervals
import KiwiLean.S0047.EnlargedProjectedShape

/-! Shape-level version of physical columnwise LR induction. No choice of
tableau, order on the individual column loads, or enumeration of groups
appears in its hypotheses; it can be iterated on genuine allocation data. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Contraction IntervalPacket Shape

private theorem join_lists {rs ss:List ℕ} {D:ℕ} (L:List (ℕ×ℕ))
    {p q:Bool} {H J M:Fin (D*D)→Prop} (u v:Fin D→ℕ) (T:ℕ)
    (lo:∀i,H i→pairWeight u v i<T) (hi:∀i,J i→T≤pairWeight u v i)
    (lM:∀i,H i→M i) (rM:∀i,J i→M i)
    (x:Masked H (columnShape rs) (inn L) p) (y:Masked J (columnShape ss) (wt L) q)
    (fit:(columnShape (rs++ss)).colLen 0≤D) :
    Masked M (columnShape (rs++ss)) (out L) (p==q):=by
  obtain ⟨ms,ha,P⟩:=x
  obtain ⟨ls,hb,Q⟩:=y
  let k:=(columnShape rs).card
  let r:=(columnShape ss).card
  have asz:(columnShape (rs++ss)).card=k+r:=by simp only [columnShape_card,List.sum_append,k,r]
  have zsz:(out L).card=k+r:=(Classical.choice (column_lr L)).card_eq.trans (congrArg₂ Nat.add ms.symm ls.symm)
  let α:Nat.Partition k:=(inn L).toPartition ms.symm
  let β:Nat.Partition r:=(wt L).toPartition ls.symm
  let γ:Nat.Partition (k+r):=(out L).toPartition zsz
  have A:YoungDiagram.ofPartition α=inn L:=YoungDiagram.ofPartition_toPartition _
  have B:YoungDiagram.ofPartition β=wt L:=YoungDiagram.ofPartition_toPartition _
  have Z:YoungDiagram.ofPartition γ=out L:=YoungDiagram.ofPartition_toPartition _
  let a:=canonicalTableau _ (rfl:(columnShape rs).card=k)
  let b:=canonicalTableau _ (rfl:(columnShape ss).card=r)
  let c:=canonicalTableau _ asz
  have pa:CompressedOccurrence a (partitionTableau α) p (maskAlphabet ha H):=by
    rw [←A] at P
    exact P k a (partitionTableau α)
  have pb:CompressedOccurrence b (partitionTableau β) q (maskAlphabet hb J):=by
    rw [←B] at Q
    exact Q r b (partitionTableau β)
  rw [←Z]
  exact Masked.of_one c (partitionTableau γ)
    (physical_column_intervals rs ss a b c ha hb fit α β γ L A B Z p q H J M u v T lo hi lM rM pa pb)

theorem masked_column_induction {α β:YoungDiagram} {D:ℕ} (L:List (ℕ×ℕ))
    {p q:Bool} {H J M:Fin (D*D)→Prop} (u v:Fin D→ℕ) (T:ℕ)
    (lo:∀i,H i→pairWeight u v i<T) (hi:∀i,J i→T≤pairWeight u v i)
    (lM:∀i,H i→M i) (rM:∀i,J i→M i)
    (x:Masked H α (inn L) p) (y:Masked J β (wt L) q)
    (fit:(hAdd α β).colLen 0≤D): Masked M (hAdd α β) (out L) (p==q):=by
  apply join_lists L u v T lo hi lM rM _ _ fit
  · simpa only [original_columns] using x
  · simpa only [original_columns] using y

#print axioms masked_column_induction
end
end KiwiLean.S0047.ColumnLR

