import KiwiLean.S0047.EnlargedPacketFoot
import KiwiLean.S0047.EnlargedColumnSector
/-! Genuine Littlewood–Richardson induction in a single detecting pair of
weight intervals. The raw local Specht factors may have overlapping full
alphabets and do not have to be globally confined to their intervals. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl KiwiLean.S0047.Allocation KiwiLean.S0047.IntervalPacket Equiv Equiv.Perm Representation
open scoped TensorProduct Classical
variable {k r d:ℕ}
theorem raw_interval_column (a:Nat.Partition k) (b:Nat.Partition r) (z:Nat.Partition (k+r))
    (L:List (ℕ×ℕ)) (A:YoungDiagram.ofPartition a=inn L)
    (B:YoungDiagram.ofPartition b=wt L) (Z:YoungDiagram.ofPartition z=out L)
    (u:IntertwiningMap (spechtRep (partitionTableau a)) (wordRep k d))
    (v:IntertwiningMap (spechtRep (partitionTableau b)) (wordRep r d))
    (W:Fin d→ℕ) (T s:ℕ)
    (fixed:∀x w,u x w≠0→(∑i,W (w i))=s)
    (x₀:Specht (partitionTableau a)) (y₀:Specht (partitionTableau b))
    (w:Fin k→Fin d) (w':Fin r→Fin d) (left:u x₀ w≠0) (right:v y₀ w'≠0)
    (lo:∀i,W (w i)<T) (hi:∀j,T≤W (w' j))
    (S:Subrepresentation (wordRep (k+r) d))
    (pure:∀ x y,positionProduct (splitEquiv k r) (u x) (v y)∈S):
    ∃f:IntertwiningMap (spechtRep (partitionTableau z)) S.toRepresentation,f≠0 :=by
  obtain ⟨F,surj⟩:=allocated_quotient a b z L A B Z
  let e:=splitEquiv k r
  let J:=joined e u.toLinearMap v.toLinearMap
  let raw:=J.comp F.toLinearMap
  obtain ⟨h,hh⟩:=surj (x₀⊗ₜ[ℂ]y₀)
  obtain ⟨low,high⟩:=joined_witness e w w' W T lo hi
  apply raw_into_subrep e (spechtRep (partitionTableau z)) S W T s raw _ _ _ h (joinPositions e w w') _ low high
  · intro g hg x
    obtain ⟨⟨g₁,g₂⟩,rfl⟩:=fiber_block_factors g hg
    have E:=LinearMap.congr_fun (F.isIntertwining' (g₁,g₂)) x
    change F ((spechtRep (partitionTableau z)) (finSumPerm g₁ g₂) x)=TensorProduct.map
      (spechtRep (partitionTableau a) g₁) (spechtRep (partitionTableau b) g₂) (F x) at E
    change J (F ((spechtRep (partitionTableau z)) (finSumPerm g₁ g₂) x))=_
    rw [E]
    exact joined_equivariant e (spechtRep (partitionTableau a)) (spechtRep (partitionTableau b)) u v g₁ g₂ (F x)
  · intro x t nt;exact joined_mass e u.toLinearMap v.toLinearMap W s fixed (F x) t nt
  · intro x;exact joined_mem e u.toLinearMap v.toLinearMap S pure (F x)
  · change joined e u.toLinearMap v.toLinearMap (F h) (joinPositions e w w')≠0
    rw [hh,joined_pure]
    simp only [positionProduct,leftWord_join,rightWord_join,IntertwiningMap.coe_toLinearMap]
    exact mul_ne_zero left right
#print axioms raw_interval_column
end
end KiwiLean.S0047.ColumnLR
