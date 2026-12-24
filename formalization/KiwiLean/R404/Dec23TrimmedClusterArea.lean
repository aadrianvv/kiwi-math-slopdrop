import KiwiLean.R404.Dec23TrimmedBandMoments
import KiwiLean.R404.Dec23ClusterBandIdentity
import KiwiLean.R404.Dec23CamiaCountingMeasure
import KiwiLean.R404.Dec23HardAreaWindows

/-! Literal area-band thresholds (not only a dyadic test) as an ordinary
sum over distinct occupied components. Infinite components automatically
fail the finite upper cutoff. The one sample's matching of macroscopic
supports may be chosen in any order. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory Metric TopologicalSpace
open scoped ENNReal NNReal Topology Classical BigOperators

theorem general_cluster_sum (A:Finset Site) (ω:Config) (E:Set Config) (W:Set Site→Site→ℝ)
    (empty:∀x,W ∅ x=0)
    (path:∀x:Site,(shiftConfig x ⁻¹' E).indicator (fun _=>(1:ℝ)) ω=W (spatialCluster ω x) x):
    spatialBandCount A E ω= ∑C∈A.image (spatialCluster ω),∑z∈A,if z∈C then W C z else 0:=by
  let c:=spatialCluster ω
  let S:=A.image c
  have image x (hx:x∈A):c x∈S:=Finset.mem_image_of_mem c hx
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
      simp [empty]
  · rw [if_neg eq]
    by_cases pos:C.Nonempty
    · rw [if_neg (mt (fibre hC pos x).mpr eq)]
    · have ec:C=∅:=Set.not_nonempty_iff_eq_empty.mp pos
      subst C
      simp


def trimmedComponent (u v m s:ℕ) (C:Set Site) (z:Site):ℝ:=
  if (u:ℕ∞)≤C.encard ∧ C.encard<(v:ℕ∞) ∧
       (¬∃y∈C,m≤latticeDist z y) ∧ (∃y∈C,s≤latticeDist z y) then 1 else 0

theorem trimmed_site_count (A:Finset Site) (ω:Config) (n m t u v:ℕ)
    (low:n≤u) (hi:v≤2*n):
    spatialBandCount A (trimmedMacroMass n m t u v) ω=
     ∑C∈A.image (spatialCluster ω),∑z∈A,if z∈C then trimmedComponent u v m (3*t) C z else 0:=by
  apply general_cluster_sum
  · intro x;simp [trimmedComponent]
  · intro x
    have arm (r:ℕ):shiftConfig x ω∈fullPlaneArm 0 r ↔ ∃y∈spatialCluster ω x,r≤latticeDist x y:=by
      change ω∈shiftConfig x ⁻¹' fullPlaneArm 0 r ↔ _
      rw [←fullPlaneArm_eq_preimage_shift]
      exact ⟨fun ⟨y,d,w⟩=>⟨y,w,d⟩,fun ⟨y,w,d⟩=>⟨y,d,w⟩⟩
    have iff:shiftConfig x ω∈trimmedMacroMass n m t u v ↔
       (u:ℕ∞)≤(spatialCluster ω x).encard ∧ (spatialCluster ω x).encard<(v:ℕ∞) ∧
       (¬∃y∈spatialCluster ω x,m≤latticeDist x y) ∧ (∃y∈spatialCluster ω x,3*t≤latticeDist x y):=by
      rw [spatialCluster_volume]
      change (((u:ℕ∞)≤_ ∧ _<(v:ℕ∞)) ∧ (((n:ℕ∞)≤_ ∧ _<((2*n:ℕ):ℕ∞)) ∧ shiftConfig x ω∉fullPlaneArm 0 m) ∧ shiftConfig x ω∈fullPlaneArm 0 (3*t)) ↔ _
      rw [arm,arm]
      exact ⟨fun ⟨⟨a,b⟩,⟨_,d⟩,e⟩=>⟨a,b,d,e⟩,fun ⟨a,b,d,e⟩=>
        ⟨⟨a,b⟩,⟨⟨(show (n:ℕ∞)≤u by exact_mod_cast low).trans a,b.trans_le (by exact_mod_cast hi)⟩,d⟩,e⟩⟩
    by_cases h:shiftConfig x ω∈trimmedMacroMass n m t u v
    · exact (Set.indicator_of_mem h _).trans (if_pos (iff.mp h)).symm
    · exact (Set.indicator_of_notMem h _).trans (if_neg (mt iff.mpr h)).symm

/-- Borel evaluation of the finite Dirac cloud, including a discontinuous
spatial gate. -/
theorem areaClusterMeasure_set (R:ℝ) (a:ℝ≥0) (C:Finset Site) (S:Set (ℝ×ℝ)) (ms:MeasurableSet S):
    (areaClusterMeasure R a C) S=a*∑z∈C,if areaPoint R z∈S then 1 else 0:=by
  rw [areaClusterMeasure,FiniteMeasure.smul_apply,smul_eq_mul]
  congr 1
  induction C using Finset.induction_on with
  | empty => simp
  | @insert x C fresh ih =>
    rw [Finset.sum_insert fresh,Finset.sum_insert fresh,FiniteMeasure.coeFn_add,Pi.add_apply,ih]
    by_cases mem:areaPoint R x∈S <;> simp [areaSingleSite,FiniteMeasure.mk_apply,Measure.dirac_apply' _ ms,mem]

theorem trimmed_component_area_core {R:ℝ} (rp:0<R) (C:Finset Site) (hc:C.Nonempty)
    {n:ℕ} (np:0<n) (u v m s:ℕ) (z:Site):
    let B:=UnmarkedArea.viewRadius (areaFiniteSupport R C hc) (areaPoint R z)
    trimmedComponent u v m s (C:Set Site) z=
      if (u:ℝ)/n≤(C.card:ℝ)/n ∧ (C.card:ℝ)/n<(v:ℝ)/n ∧ B<(m:ℝ)/R ∧ (s:ℝ)/R≤B then 1 else 0:=by
  intro B
  obtain ⟨y,hy,r,top⟩:=finite_view_radius_max rp C hc z
  change B=(latticeDist z y:ℝ)/R at r
  have gate (k:ℕ):(∃x∈(C:Set Site),k≤latticeDist z x)↔(k:ℝ)/R≤B:=by
    rw [r,div_le_div_iff_of_pos_right rp]
    exact ⟨fun ⟨x,hx,L⟩=>by exact_mod_cast L.trans (top x hx),fun L=>⟨y,hy,by exact_mod_cast L⟩⟩
  have nn:0<(n:ℝ):=Nat.cast_pos.mpr np
  simp only [trimmedComponent,Set.encard_coe_eq_coe_finsetCard,gate,not_le,div_le_div_iff_of_pos_right nn,div_lt_div_iff_of_pos_right nn,
    Nat.cast_le,Nat.cast_lt]

#print axioms trimmed_site_count
#print axioms areaClusterMeasure_set
#print axioms trimmed_component_area_core
end KiwiLean.R404.Triangular.RecordCross
end
