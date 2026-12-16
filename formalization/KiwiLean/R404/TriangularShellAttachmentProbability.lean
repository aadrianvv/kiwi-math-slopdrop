import KiwiLean.R404.TriangularShellAttachmentCount
import KiwiLean.R404.TriangularRepresentativeOuterProbability

/-! R404: FISHER (4) for the actual triangular shell and actual
integer attachment count. The four literal orientation events pay
the exact same independent inner-arm probability. The hypotheses
are explicit standard planar topology, finite BK and local RSW. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

open RectangleCrossing

def shellAttachmentBad (s t : ℕ) [Fact (0 < t)] (cutoff : ℝ) : Set Config :=
  radialShell clusterRadius ((4*s : ℕ) : ℝ) ∩
    {ω | gridActualCount (R := 4*s) (t := t) ω ≤ cutoff}

theorem shellAttachmentBad_subset_oriented_arm_and_outerBad {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (hInner : 0 < (4*s)/10) (hSides : CrosscutTwoSides s)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (cutoff : ℝ) :
    shellAttachmentBad s t cutoff ⊆ ⋃ swap : Bool, ⋃ turn : Bool,
      orientConfig swap turn ⁻¹' (fullPlaneArm 0 ((4*s)/10) ∩ representativeExteriorBad s t cutoff) := by
  rintro ω ⟨hShell,hBad⟩
  have hReach : ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω := by
    simpa only [ENNReal.ofReal_natCast] using hShell.1
  obtain ⟨sw,turn,r,hR⟩ := radius_arm_contains_rectangleCrossing hs hReach
  let ω' := orientConfig sw turn ω
  have hrV (x : Site) (hx : x ∈ r.vertices) : x ∈ originCluster ω' :=
    (originCluster_orientConfig_iff sw turn).mpr (hR x hx)
  have hrO : r.allOpen ω' := fun x hx => (mem_originCluster_iff_walk.mp (hrV x hx)).target_mem
  obtain ⟨v,hv,hvPath⟩ := r.exists_representative_in_same_crossing_cluster hSides.accessible hrO
  let T : CrossingTrace s := ⟨v.trace,⟨v,rfl⟩⟩
  let c := canonicalCrossing T
  have hcT : c.trace = v.trace := trace_canonicalCrossing T
  have hcV : c.vertices = v.vertices := c.vertices_eq_of_trace_eq hcT
  have hc : ω' ∈ c.representativeEvent := by
    rwa [c.representativeEvent_eq_of_trace_eq hcT]
  have hcRoot : c.path 0 ∈ originCluster ω' := by
    have hu : c.path 0 ∈ v.vertices := by rw [← hcV]; exact ⟨0,rfl⟩
    exact mem_originCluster_iff_walk.mpr ((mem_originCluster_iff_walk.mp (hrV _ ⟨0,rfl⟩)).trans
      ((hvPath (c.path 0) hu).mono inter_subset_left))
  have hRoot := (originCluster_orientConfig_iff sw turn).mp hcRoot
  have hCnt := gridAttachmentCountFrom_oriented_le_actual (t := t) (by omega : 0 < 4*s) sw turn hRoot henv
  have hOuter : ω' ∈ representativeExteriorBad s t cutoff :=
    mem_iUnion.mpr ⟨T,hc,hCnt.trans hBad⟩
  have hArm : ω' ∈ fullPlaneArm 0 ((4*s)/10) := by
    rw [origin_fullPlaneArm_eq_radius hInner]
    change (((4*s)/10 : ℕ) : ℝ≥0∞) ≤ clusterRadius (orientConfig sw turn ω)
    rw [clusterRadius_orientConfig]
    exact (by exact_mod_cast Nat.div_le_self (4*s) 10 : (((4*s)/10 : ℕ) : ℝ≥0∞) ≤ (4*s : ℕ)).trans hReach
  exact mem_iUnion.mpr ⟨sw,mem_iUnion.mpr ⟨turn,hArm,hOuter⟩⟩

theorem measureReal_shellAttachmentBad_le {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (ht : 20 ≤ t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (hSides : CrosscutTwoSides s) (p : Set.Icc (0 : ℝ) 1) (hBK : HorizontalCrossingBK s p)
    {c₀ c₁ c₂ c₃ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hBlock : c₀ ≤ (siteLaw p).real (closedVerticalCrossing s))
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (hRSW : ∀ T : CrossingTrace s, (canonicalCrossing T).PreparedRSW Fact.out hlarge C p c₁ c₂ c₃) :
    (siteLaw p).real (shellAttachmentBad s t ((c₁*c₂*c₃/2)*(C.size : ℝ))) ≤
      4 * (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) *
        (c₀⁻¹ * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*(C.size : ℝ)))) := by
  let cutoff := (c₁*c₂*c₃/2)*(C.size : ℝ)
  let A := fullPlaneArm 0 ((4*s)/10) ∩ representativeExteriorBad s t cutoff
  have hA : MeasurableSet A := (measurableSet_fullPlaneArm 0 ((4*s)/10)).inter
    (measurableSet_representativeExteriorBad s t cutoff)
  have hMp (swap turn : Bool) : (siteLaw p).real (orientConfig swap turn ⁻¹' A) = (siteLaw p).real A := by
    have hm := measurePreserving_orientConfig swap turn p
    rw [← map_measureReal_apply hm.measurable hA,hm.map_eq]
  have hInner : 0 < (4*s)/10 := by omega
  calc
    _ ≤ (siteLaw p).real (⋃ swap : Bool, ⋃ turn : Bool, orientConfig swap turn ⁻¹' A) :=
      measureReal_mono (shellAttachmentBad_subset_oriented_arm_and_outerBad hs hInner hSides henv cutoff)
    _ ≤ ∑ swap : Bool, (siteLaw p).real (⋃ turn : Bool, orientConfig swap turn ⁻¹' A) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ swap : Bool, ∑ turn : Bool, (siteLaw p).real (orientConfig swap turn ⁻¹' A) :=
      Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
    _ = 4 * (siteLaw p).real A := by simp [hMp]; ring
    _ = 4 * (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) *
          (siteLaw p).real (representativeExteriorBad s t cutoff) := by
      rw [show (siteLaw p).real A = _ from measureReal_innerArm_inter_representativeExteriorBad_eq hs p cutoff]
      ring
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (measureReal_representativeExteriorBad_le hs ht hlarge C hSides p hBK hc₀ hc₀₁ hBlock h₁ h₂ h₃ henv hRSW)
      (mul_nonneg (by norm_num) measureReal_nonneg)

#print axioms shellAttachmentBad_subset_oriented_arm_and_outerBad
#print axioms measureReal_shellAttachmentBad_le

end KiwiLean.R404.Triangular
