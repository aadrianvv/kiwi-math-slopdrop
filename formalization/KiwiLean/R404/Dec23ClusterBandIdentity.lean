import KiwiLean.R404.Dec23UnrootedBandMass
import KiwiLean.R404.TriangularReservoirAtoms

/-! Pathwise expression in the *unlabelled cluster ensemble*. Distinct
components meeting the testing cell are counted once. Each contributes
its own occupied area in the cell with the two radial cutoffs, and only
when its total lattice volume lies in the prescribed dyadic band. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Finset MeasureTheory Real
open scoped ENNReal Classical BigOperators

def spatialCluster (ω:Config) (z:Site):Set Site:={x|Walk (openSites ω) z x}

theorem spatialCluster_eq_shift (ω:Config) (z:Site):
    spatialCluster ω z=(fun x:Site=>z+x) '' (originCluster (shiftConfig z ω)):=by
  ext x
  constructor
  · intro h
    refine ⟨-z+x,mem_originCluster_iff_walk.mpr ?_,by abel⟩
    have H:=h.add_left (-z) (V:=openSites (shiftConfig z ω)) (fun u hu=>by
        change ω (z+(-z+u))=true
        simpa only [←add_assoc,add_neg_cancel,zero_add] using (show ω u=true from hu))
    simpa only [neg_add_cancel] using H
  · rintro ⟨x,h,rfl⟩
    simpa only [add_zero] using (mem_originCluster_iff_walk.mp h).add_left z (V:=openSites ω) (fun _ hu=>hu)

theorem spatialCluster_volume (ω:Config) (z:Site):
    (spatialCluster ω z).encard=clusterVolume (shiftConfig z ω):=by
  rw [spatialCluster_eq_shift]
  exact ((add_left_injective z).injOn).encard_image

/-- A rooted radius gate that can be evaluated solely on the unlabelled
set C, its size and its occupied site z. -/
def clusterBandWeight (n m s:ℕ) (C:Set Site) (z:Site):ℝ:=
  if (n:ℕ∞)≤C.encard ∧ C.encard<((2*n:ℕ):ℕ∞) ∧
       (¬∃y∈C,m≤latticeDist z y) ∧ (∃y∈C,s≤latticeDist z y) then 1 else 0

private theorem occupies_iff (ω:Config) (z:Site) (n m s:ℕ):
    shiftConfig z ω∈macroscopicSealedBand n m s ↔
      (n:ℕ∞)≤(spatialCluster ω z).encard ∧ (spatialCluster ω z).encard<((2*n:ℕ):ℕ∞) ∧
       (¬∃y∈spatialCluster ω z,m≤latticeDist z y) ∧ (∃y∈spatialCluster ω z,s≤latticeDist z y):=by
  have arm (r:ℕ):shiftConfig z ω∈fullPlaneArm 0 r ↔ ∃y∈spatialCluster ω z,r≤latticeDist z y:=by
    change ω∈shiftConfig z ⁻¹' fullPlaneArm 0 r ↔ _
    rw [←fullPlaneArm_eq_preimage_shift]
    constructor
    · rintro ⟨y,d,w⟩;exact ⟨y,w,d⟩
    · rintro ⟨y,w,d⟩;exact ⟨y,d,w⟩
  rw [spatialCluster_volume]
  change (((_≤clusterVolume (shiftConfig z ω) ∧ clusterVolume (shiftConfig z ω)<_) ∧
    shiftConfig z ω∉fullPlaneArm 0 m) ∧ shiftConfig z ω∈fullPlaneArm 0 s) ↔ _
  rw [arm,arm]
  exact and_assoc.trans (and_congr_right (fun _=>and_assoc))

theorem spatial_band_count_eq_distinct_clusters (A:Finset Site) (ω:Config) (n m s:ℕ):
    spatialBandCount A (macroscopicSealedBand n m s) ω=
      ∑ C∈A.image (spatialCluster ω),∑ z∈A,if z∈C then clusterBandWeight n m s C z else 0:=by
  let c:=spatialCluster ω
  let S:=A.image c
  let W:=clusterBandWeight n m s
  have image x (hx:x∈A):c x∈S:=Finset.mem_image_of_mem c hx
  have path (x:Site):(shiftConfig x ⁻¹' macroscopicSealedBand n m s).indicator (fun _=>(1:ℝ)) ω=W (c x) x:=by
    by_cases h:shiftConfig x ω∈macroscopicSealedBand n m s
    · have h':ω∈shiftConfig x ⁻¹' macroscopicSealedBand n m s:=h
      rw [Set.indicator_of_mem h']
      exact (if_pos ((occupies_iff ω x n m s).mp h)).symm
    · have h':ω∉shiftConfig x ⁻¹' macroscopicSealedBand n m s:=h
      rw [Set.indicator_of_notMem h']
      exact (if_neg (mt (occupies_iff ω x n m s).mpr h)).symm
  have fibre {C:Set Site} (hC:C∈S) (pos:C.Nonempty) (x:Site):c x=C ↔ x∈C:=by
    obtain ⟨y,_,eq⟩:=Finset.mem_image.mp hC
    subst C
    constructor
    · intro H
      obtain ⟨w,hw⟩:=pos
      have g:Walk (openSites ω) x w:=H.symm ▸ hw
      exact H ▸ (show x∈c x from Walk.refl g.1)
    · intro H
      have g:Walk (openSites ω) y x:=H
      ext w
      exact ⟨fun e=>g.trans e,fun e=>g.symm.trans e⟩
  unfold spatialBandCount
  simp_rw [path]
  rw [←Finset.sum_fiberwise_of_maps_to image]
  apply Finset.sum_congr rfl
  intro C hC
  rw [Finset.sum_filter]
  apply Finset.sum_congr rfl
  intro x _
  by_cases eq:c x=C
  · rw [if_pos eq,eq]
    by_cases pos:C.Nonempty
    · rw [if_pos ((fibre hC pos x).mp eq)]
    · have ec:C=∅:=Set.not_nonempty_iff_eq_empty.mp pos
      subst C
      simp [W,clusterBandWeight]
  · rw [if_neg eq]
    by_cases pos:C.Nonempty
    · rw [if_neg (mt (fibre hC pos x).mpr eq)]
    · have ec:C=∅:=Set.not_nonempty_iff_eq_empty.mp pos
      subst C
      simp

#print axioms spatialCluster_volume
#print axioms spatial_band_count_eq_distinct_clusters
end KiwiLean.R404.Triangular.RecordCross
end
