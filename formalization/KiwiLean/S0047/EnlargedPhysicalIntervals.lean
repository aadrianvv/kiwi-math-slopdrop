import KiwiLean.S0047.EnlargedRawColumnSector
import KiwiLean.S0047.EnlargedRawSignedHorizontal
import KiwiLean.S0047.EnlargedRawMaskedWitness
/-! Genuine physical two-interval Littlewood–Richardson induction.
Two projected sign witnesses whose row-pair weights lie in ordered disjoint
intervals suffice. No hypothesis about vectors, sector-image containment,
or existence of a representation-theoretic lift is made. The output retains
a common outer mask, which makes the step composable. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl OAI.Saxl.Columns Representation Contraction IntervalPacket
open scoped TensorProduct Classical
private theorem mask_zero_else {n d:ℕ} (H:Fin d→Prop) (x:WordSpace n d) (w:Fin n→Fin d):
    wordMask H x w=if ∀i,H (w i) then x w else 0:=by
  classical
  exact coordinateProjection_apply _ _ _

theorem physical_column_intervals {k r D:ℕ} (rs ss:List ℕ)
    (a:Tableau k (columnShape rs)) (b:Tableau r (columnShape ss))
    (c:Tableau (k+r) (columnShape (rs++ss))) (h:(columnShape rs).colLen 0≤D)
    (j:(columnShape ss).colLen 0≤D) (l:(columnShape (rs++ss)).colLen 0≤D)
    (α:Nat.Partition k) (β:Nat.Partition r) (γ:Nat.Partition (k+r)) (L:List (ℕ×ℕ))
    (A:YoungDiagram.ofPartition α=inn L) (B:YoungDiagram.ofPartition β=wt L) (Z:YoungDiagram.ofPartition γ=out L)
    (p q:Bool) (H J M:Fin (D*D)→Prop)
    (u v:Fin D→ℕ) (T:ℕ)
    (lo:∀i,H i→pairWeight u v i<T) (hi:∀i,J i→T≤pairWeight u v i)
    (leftM:∀i,H i→M i) (rightM:∀i,J i→M i)
    (left:CompressedOccurrence a (partitionTableau α) p (maskAlphabet h H))
    (right:CompressedOccurrence b (partitionTableau β) q (maskAlphabet j J)):
    CompressedOccurrence c (partitionTableau γ) (p==q) (maskAlphabet l M):=by
  classical
  obtain ⟨f,mem,x,w,nw,Hw⟩:=raw_masked_witness a (partitionTableau α) p h H left
  obtain ⟨g,gem,y,w',nw',Jw⟩:=raw_masked_witness b (partitionTableau β) q j J right
  let U:=compressedMap c (p==q) (maskAlphabet l M)
  let W:=pairWeight u v
  let s:=rowMass a (u ∘ Fin.castLE h)+rowMass a (v ∘ Fin.castLE h)
  let f':=(wordMask M).comp f
  let g':=(wordMask M).comp g
  refine raw_interval_column α β γ L A B Z f' g' W T s ?_ x y w w' ?_ ?_ (fun i=>lo _ (Hw i)) (fun i=>hi _ (Jw i)) U.range ?_
  · intro x' w₀ ne
    change wordMask M (f x') w₀≠0 at ne
    rw [mask_zero_else] at ne
    have nf:f x' w₀≠0:=by intro bad;rw [bad,ite_self] at ne;exact ne rfl
    exact raw_mass a h u v p (mem x') w₀ nf
  · change wordMask M (f x) w≠0
    rw [mask_zero_else,ite_eq_left (fun i=>leftM _ (Hw i))]
    exact nw
  · change wordMask M (g y) w'≠0
    rw [mask_zero_else,ite_eq_left (fun i=>rightM _ (Jw i))]
    exact nw'
  · intro x' y'
    change positionProduct finSumFinEquiv.symm (wordMask M (f x')) (wordMask M (g y'))∈U.range
    rw [←wordMask_split]
    obtain ⟨Q,hQ⟩:=raw_signed_horizontal rs ss a b c p q h j l (f x') (g y') (mem x') (gem y')
    exact ⟨Q,congrArg (wordMask M) hQ⟩
#print axioms physical_column_intervals
end
end KiwiLean.S0047.ColumnLR
