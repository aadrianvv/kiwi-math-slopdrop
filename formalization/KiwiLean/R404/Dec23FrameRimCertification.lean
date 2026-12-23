import KiwiLean.R404.Dec23FixedCellArmGate
import KiwiLean.R404.Dec23FullPlaneSpatialClusters
/-! Honest finite-cluster identification with one extra **unweighted**
terminal. A macroscopic in-frame piece reaching the observation core but
not the inner vertex rim equals the actual full-plane component, not a
finite truncation of the infinite cluster. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical

def occupiedRim (D:Set Site):Set Site:={z|z∈D ∧ ∃y,adjacent z y ∧ y∉D}

theorem sealed_piece_is_unrestricted {U D F:Set Site}{x:Site}(hx:x∈D)(inside:D⊆F)
    (miss:Disjoint (sitePiece (U∩F) x) (occupiedRim D)):
    sitePiece (U∩F) x=sitePiece U x ∧ sitePiece U x⊆D:=by
  have within {y:Site}(P:Walk U x y):Walk (U∩D) x y:=by
    rcases P.stay_or_first_exit hx with W|⟨a,b,W,step,_,out⟩
    · exact W
    · have h: a∈sitePiece (U∩F) x:=W.mono (inter_subset_inter_right _ inside)
      exact (Set.disjoint_left.mp miss h ⟨W.target_mem.2,b,step,out⟩).elim
  exact ⟨Set.Subset.antisymm (fun _ P=>P.mono inter_subset_left)
     (fun _ P=>(within P).mono (inter_subset_inter_right _ inside)),fun _ P=>(within P).target_mem.2⟩

theorem sealed_true_cluster_size (ω:Config)(D:Finset Site){F:Set Site}{x:Site}
    (hx:x∈D)(inside:(D:Set Site)⊆F)
    (miss:Disjoint (sitePiece (openSites ω∩F) x) (occupiedRim D)):
    clusterVolume (shiftConfig x ω)=((D.filter (fun z=>z∈sitePiece (openSites ω∩F) x)).card:ℕ∞):=by
  obtain ⟨eq,sub⟩:=sealed_piece_is_unrestricted hx inside miss
  rw [←spatialCluster_volume]
  change (sitePiece (openSites ω) x).encard=_
  have E:sitePiece (openSites ω) x=(↑(D.filter (fun z=>z∈sitePiece (openSites ω∩F) x)):Set Site):=by
    ext z
    constructor
    · intro h
      exact Finset.mem_filter.mpr ⟨sub h,eq.symm ▸ h⟩
    · intro h
      exact eq ▸ (Finset.mem_filter.mp h).2
  rw [E,Set.encard_coe_eq_coe_finsetCard]

#print axioms sealed_piece_is_unrestricted
#print axioms sealed_true_cluster_size
end KiwiLean.R404.Triangular.RecordCross
end
