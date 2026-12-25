import KiwiLean.S0047.EnlargedRawMaskedWitness
import KiwiLean.S0047.EnlargedTwistJoinBilinear
import KiwiLean.S0047.EnlargedTwistJoinLR
/-! Genuine physical three-block allocation: actual projected Specht
maps in disjoint ordered letter intervals, with the bottom type taller
than the top type, give both flip signs on the transposed target. -/
namespace KiwiLean.S0047.ColumnLR
noncomputable section
open OAI.Saxl KiwiLean.S0047.Allocation KiwiLean.S0047.IntervalPacket KiwiLean.S0047.Contraction Representation
open scoped TensorProduct
variable {t m b D k h:ℕ} {α β γ δ ε:YoungDiagram}

theorem three_physical_twisted (atop:Tableau t β)(amid:Tableau m γ)
    (abot:Tableau b δ)(a:Tableau ((t+m)+b) α)(self:α.transpose=α)
    (middleCols:β.transpose.rowLens++γ.transpose.rowLens=ε.transpose.rowLens)
    (allCols:ε.transpose.rowLens++δ.transpose.rowLens=α.transpose.rowLens)
    (ht:β.colLen 0≤D)(hm:γ.colLen 0≤D)(hb:δ.colLen 0≤D)(he:ε.colLen 0≤D)(ha:α.colLen 0≤D)
    (botBound:∀j,ε.transpose.rowLens.length≤j→α.colLen j≤k)(topLen:k=β.transpose.rowLens.length)
    (A:Nat.Partition t)(B:Nat.Partition m)(C:Nat.Partition b)
    (P:Nat.Partition (t+m))(Q:Nat.Partition ((t+m)+b))
    (height:h≤(YoungDiagram.ofPartition C).colLen 0)(small:(YoungDiagram.ofPartition A).colLen 0<h)
    (F:IntertwiningMap (sourceBlock P) (packetProduct A B))(surjF:Function.Surjective F)
    (G:IntertwiningMap (sourceBlock Q) (packetProduct P C))(surjG:Function.Surjective G)
    (p q r:Bool)(H J K:Fin (D*D)→Prop)
    (u v:Fin D→ℕ)(T₁ T₂:ℕ)(ord:T₁≤T₂)
    (topLo:∀i,H i→pairWeight u v i<T₁)(midLo:∀i,J i→pairWeight u v i<T₂)
    (midHi:∀i,J i→T₁≤pairWeight u v i)(botHi:∀i,K i→T₂≤pairWeight u v i)
    (top:CompressedOccurrence atop (partitionTableau A) p (maskAlphabet ht H))
    (middle:CompressedOccurrence amid (partitionTableau B) q (maskAlphabet hm J))
    (bottom:CompressedOccurrence abot (partitionTableau C) r (maskAlphabet hb K)):
    ∀ flip:Bool,0<signedMultiplicity a (transposeTableau (partitionTableau Q)) flip:=by
  obtain ⟨U,umem,x,w,nu,wH⟩:=raw_masked_witness atop (partitionTableau A) p ht H top
  obtain ⟨V,vmem,y,z,nv,zJ⟩:=raw_masked_witness amid (partitionTableau B) q hm J middle
  obtain ⟨W,wmem,s,qw,nw,qK⟩:=raw_masked_witness abot (partitionTableau C) r hb K bottom
  let R:=physicalRaw a ha
  let P':IntertwiningMap (selectedRep a k h).toRepresentation (wordRep ((t+m)+b) (D*D)):=R.comp {
    toLinearMap:=(selectedRep a k h).toSubmodule.subtype
    isIntertwining' _:=rfl }
  have uraw (x):U x∈(physicalRaw atop ht).range:=by
    obtain ⟨z,hz⟩:=umem x
    exact ⟨z.val,hz⟩
  have vraw (x):V x∈(physicalRaw amid hm).range:=by
    obtain ⟨z,hz⟩:=vmem x
    exact ⟨z.val,hz⟩
  have wraw (x):W x∈(physicalRaw abot hb).range:=by
    obtain ⟨z,hz⟩:=wmem x
    exact ⟨z.val,hz⟩
  have pure (i j l):
      threeWord (U i) (V j) (W l)∈P'.range:=by
    obtain ⟨z,mem,eq⟩:=three_raw_in_selected_image atop amid abot a middleCols allCols ht hm hb he ha
      botBound topLen (partitionTableau A) (partitionTableau C) height small U W uraw wraw (V j) (vraw j) i l
    exact ⟨⟨z,mem⟩,eq⟩
  let s₁:=rowMass atop (u ∘ Fin.castLE ht)+rowMass atop (v ∘ Fin.castLE ht)
  let s₂:=rowMass amid (u ∘ Fin.castLE hm)+rowMass amid (v ∘ Fin.castLE hm)
  obtain ⟨f,nf⟩:=three_sector_quotient_lift A B C P Q F surjF G surjG U V W
    (pairWeight u v) T₁ T₂ s₁ s₂ ord
    (fun x z ne=>raw_mass atop ht u v p (umem x) z ne)
    (fun y z ne=>raw_mass amid hm u v q (vmem y) z ne)
    x y s w z qw nu nv nw (fun i=>topLo _ (wH i)) (fun i=>midLo _ (zJ i))
    (fun i=>midHi _ (zJ i)) (fun i=>botHi _ (qK i)) P'.range pure
  exact transposed_of_packet_image a self (partitionTableau Q) P' f nf

#print axioms three_physical_twisted
end
end KiwiLean.S0047.ColumnLR
