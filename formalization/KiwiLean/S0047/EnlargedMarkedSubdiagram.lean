import KiwiLean.S0047.EnlargedMarkedReserve
import KiwiLean.S0047.EnlargedMarkedLR
import KiwiLean.S0047.BaseCoverAllRegular

/-! The exact subdiagram-to-signed-actual transfer for the marked enlarged
source. Only the ordinary constituent of the complementary band is required;
both signs of the original target come from the strict triangle theorem. -/
namespace KiwiLean.S0047.Marked
noncomputable section
open OAI.Saxl OAI.Saxl.Columns OAI.UniversalTensorSquare ColumnLR Representation Shape

theorem signed_of_reserved_subband {n M b δ:ℕ} (hm:10≤M)
    (t:Tableau n (candidate M b δ)) (x y:ℕ) (l:List ℕ)
    (μ:YoungDiagram) (orig:μ=columnShape ((x+3)::(y+2)::l))
    (V:Tableau n μ) (s:YoungDiagram) (size:s.card=candidateBandSize t)
    (inc:s≤columnShape (x::y::l))
    (band:∀u:Tableau (candidateBandSize t) s,∃f:IntertwiningMap (spechtRep u)
      (cyclic (wordRep _ _) (candidateBandWord (by omega:4≤M) t)).toRepresentation,f≠0):
    ∀p,0<signedMultiplicity t V p:=by
  obtain ⟨L,B,C,reg⟩:=reserved_band_columns (M-2) x y l s inc
  have E:out L=μ:=C.trans orig.symm
  have ns:μ.card=n:=by simpa using (Fintype.card_congr V).symm
  have ts:(inn L).card=(staircase (M-2)).card:=by
    have H:=(Classical.choice (column_lr L)).card_eq
    rw [B,E,size,ns] at H
    have G:=candidateBandSize_add t
    omega
  let a:Nat.Partition (staircase (M-2)).card :=(inn L).toPartition ts
  let c:Nat.Partition (candidateBandSize t):=s.toPartition size
  let z:Nat.Partition n:=μ.toPartition ns
  have A:YoungDiagram.ofPartition a=inn L:=YoungDiagram.ofPartition_toPartition _
  have Q:YoungDiagram.ofPartition c=s:=YoungDiagram.ofPartition_toPartition _
  have Z:YoungDiagram.ofPartition z=μ:=YoungDiagram.ofPartition_toPartition _
  have aR:Cut.RegularCyclicShape (M-2) (partitionDiagram a):=by
    change Cut.RegularCyclicShape _ (YoungDiagram.ofPartition _)
    rwa [A]
  have cy:=BaseCert.all_regular_staircases (M-2) (by omega) _ aR (partitionTableau a)
  have f:∃f:IntertwiningMap (spechtRep (partitionTableau c))
    (cyclic (wordRep _ _) (candidateBandWord (by omega:4≤M) t)).toRepresentation,f≠0:=by
    change partitionDiagram c=s at Q
    rw [←Q] at band
    exact band _
  have G:=marked_column_signed (by omega:4≤M) t a c z L A (Q.trans B.symm) (Z.trans E.symm) cy f
  intro p
  rw [←signedMultiplicity_shape rfl Z t t (partitionTableau z) V p]
  exact G p

#print axioms signed_of_reserved_subband
end
end KiwiLean.S0047.Marked

