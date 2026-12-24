import KiwiLean.R404.TriangularTerminalRecords
import KiwiLean.R404.TriangularFisherAttachmentBound

/-! R404 §5: the actual terminal records have the same quantitative
few-attachments bound as a bounded shell. The crossing selection only
uses that the origin cluster reaches r, not that it stays inside 2r. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter Function
open scoped ENNReal Classical BigOperators

namespace KiwiLean.R404.Triangular

open RectangleCrossing

theorem gridAttachedToOrigin_iff_globalAttached {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    {ω : Config} (i : Fin (gridSize (gridModeOf R t ω))) :
    ω ∈ gridAttachedToOrigin (gridPickedBox (gridModeOf R t ω) i) ↔
      (gridContourGeometry hR (gridModeOf R t ω)).Attached ω i := by
  let m := gridModeOf R t ω
  let G := gridContourGeometry hR m
  let b := gridPickedBox m i
  let C := gridPickedCandidate m i
  have hC : AnnularCandidate.select (gridCenter t b.val) t ω = some C :=
    (Option.some_get (gridPicked m i).property).symm
  have hG := gridContourGeometry_opened (t := t) hR ω
  have he (x : Site) (hx : x ∈ C.boundary) : x ∈ originCluster ω ↔ x ∈ G.exteriorCluster ω :=
    G.mem_originCluster_iff_exterior hG (G.boundary_subset_exterior i hx)
  constructor
  · rintro ⟨D,hD,x,hx,h⟩
    have hEq : C = D := Option.some.inj (hC.symm.trans hD)
    subst D
    exact ⟨x,hx,(he x hx).mp h⟩
  · rintro ⟨x,hx,h⟩
    exact ⟨C,hC,x,hx,(he x hx).mpr h⟩

theorem gridActualCount_eq_global_layout_card {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    (ω : Config) :
    gridActualCount (R := R) (t := t) ω =
      (Fintype.card {i : Fin (gridSize (gridModeOf R t ω)) //
        (gridContourGeometry hR (gridModeOf R t ω)).Attached ω i} : ℝ) := by
  let m := gridModeOf R t ω
  let A := {i : Fin (gridSize m) // (gridContourGeometry hR m).Attached ω i}
  let B := {b : GridBox R t // ω ∈ gridAttachedToOrigin b}
  let f (i : A) : B := ⟨gridPickedBox m i.val,
    (gridAttachedToOrigin_iff_globalAttached hR i.val).mpr i.property⟩
  have hf : Bijective f := by
    constructor
    · intro a b he
      have hb : gridPickedBox m a.val = gridPickedBox m b.val :=
        congrArg (fun x : B => x.val) he
      exact Subtype.ext (gridPickedBox_injective m hb)
    · intro b
      obtain ⟨C,hC,_,_,_⟩ := b.property
      have hb : (m b.val).isSome := by change (AnnularCandidate.select _ _ ω).isSome; simp [hC]
      let b' : GridPicked m := ⟨b.val,hb⟩
      let i := Fintype.equivFin (GridPicked m) b'
      have hi : gridPickedBox m i = b.val := by simp [i,gridPickedBox,gridPicked,b']
      have hB : ω ∈ gridAttachedToOrigin (gridPickedBox m i) := by rw [hi]; exact b.property
      exact ⟨⟨i,(gridAttachedToOrigin_iff_globalAttached hR i).mp hB⟩,Subtype.ext hi⟩
  rw [gridActualCount,trialCount_eq_card_subtype]
  exact_mod_cast (Fintype.card_congr (Equiv.ofBijective f hf)).symm

theorem gridActualCount_eq_terminal_count {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    (henv : ∀ b : GridBox R t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    {ω : Config} {q : (gridExploration hR henv).TerminalCode}
    (hq : ω ∈ (gridExploration hR henv).terminalRecord q) :
    gridActualCount (R := R) (t := t) ω = ((gridExploration hR henv).terminalCount q : ℝ) := by
  let X := gridExploration hR henv
  rw [← X.terminalRead_eq_of_mem hq,gridActualCount_eq_global_layout_card hR]
  congr 1
  change Fintype.card {i : Fin (gridSize (gridModeOf R t ω)) //
      (gridContourGeometry hR (gridModeOf R t ω)).Attached ω i} =
    Fintype.card ↥(X.terminalAttached (gridModeOf R t ω) ω)
  let e : {i : Fin (gridSize (gridModeOf R t ω)) //
      (gridContourGeometry hR (gridModeOf R t ω)).Attached ω i} ≃
    ↥(X.terminalAttached (gridModeOf R t ω) ω) :=
    Equiv.subtypeEquivRight fun i => by
      let G := gridContourGeometry hR (gridModeOf R t ω)
      have hi : G.Attached ω i ↔
          i ∈ (Finset.univ.filter (G.Attached ω) : Finset (Fin (gridSize (gridModeOf R t ω)))) :=
        ⟨fun h => Finset.mem_filter.mpr ⟨Finset.mem_univ i,h⟩,
          fun h => (Finset.mem_filter.mp h).2⟩
      exact hi
  exact Fintype.card_congr e

def reachAttachmentBad (s t : ℕ) [Fact (0 < t)] (cutoff : ℝ) : Set Config :=
  {ω | ((4*s : ℕ) : ℝ≥0∞) ≤ clusterRadius ω ∧ gridActualCount (R := 4*s) (t := t) ω ≤ cutoff}

theorem reachAttachmentBad_subset_oriented_arm_and_outerBad {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (hInner : 0 < (4*s)/10) (hSides : CrosscutTwoSides s)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (cutoff : ℝ) :
    reachAttachmentBad s t cutoff ⊆ ⋃ swap : Bool, ⋃ turn : Bool,
      orientConfig swap turn ⁻¹' (fullPlaneArm 0 ((4*s)/10) ∩ representativeExteriorBad s t cutoff) := by
  rintro ω ⟨hReach,hBad⟩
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

/-- FISHER (4) for a terminal shell: only the reach-to-r test is
used. No upper cutoff of the radius or of the exterior mass enters. -/
theorem measureReal_terminal_grid_badEvent_le_FISHER4 {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (ht : 20 ≤ t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (hSides : CrosscutTwoSides s) (p : Set.Icc (0 : ℝ) 1) (hBK : HorizontalCrossingBK s p)
    {A c₀ c₁ c₂ c₃ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1)
    (hBlock : c₀ ≤ (siteLaw p).real (closedVerticalCrossing s))
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (hOneArm : (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) ≤ A * (4*(s : ℝ)) ^ (-armExponent))
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (hRSW : ∀ T : CrossingTrace s, (canonicalCrossing T).PreparedRSW Fact.out hlarge C p c₁ c₂ c₃) :
    let hR : 0 < 4*s := by omega
    let X := gridExploration hR henv
    (siteLaw p).real ((X.terminalPartition hR p).badEvent ((c₁*c₂*c₃/2)*attachmentScale s t)) ≤
      (4*A*c₀⁻¹) * (4*(s : ℝ)) ^ (-armExponent) *
        Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t)) := by
  intro hR X
  let B := (c₁*c₂*c₃/2)*attachmentScale s t
  let cutoff := (c₁*c₂*c₃/2)*(C.size : ℝ)
  let E := fullPlaneArm 0 ((4*s)/10) ∩ representativeExteriorBad s t cutoff
  have hCount : attachmentScale s t ≤ C.size := attachmentScale_le_column_count Fact.out C
  have hB : B ≤ cutoff := mul_le_mul_of_nonneg_left hCount (by positivity)
  have hsub : (X.terminalPartition hR p).badEvent B ⊆ reachAttachmentBad s t cutoff := by
    intro ω h
    obtain ⟨i,hi⟩ := mem_iUnion.mp h
    have hRec : ω ∈ X.terminalRecord i.val := hi
    constructor
    · simpa only [ENNReal.ofReal_natCast] using hRec.2.1.1
    · rw [gridActualCount_eq_terminal_count hR henv hRec]
      exact i.property.le.trans hB
  have hE : MeasurableSet E := (measurableSet_fullPlaneArm 0 _).inter
    (measurableSet_representativeExteriorBad s t cutoff)
  have hMp (swap turn : Bool) : (siteLaw p).real (orientConfig swap turn ⁻¹' E) = (siteLaw p).real E := by
    have hm := measurePreserving_orientConfig swap turn p
    rw [← map_measureReal_apply hm.measurable hE,hm.map_eq]
  have hInner : 0 < (4*s)/10 := by omega
  calc
    _ ≤ (siteLaw p).real (⋃ swap : Bool, ⋃ turn : Bool, orientConfig swap turn ⁻¹' E) :=
      measureReal_mono (hsub.trans (reachAttachmentBad_subset_oriented_arm_and_outerBad hs hInner hSides henv cutoff))
    _ ≤ ∑ swap : Bool, (siteLaw p).real (⋃ turn : Bool, orientConfig swap turn ⁻¹' E) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ swap : Bool, ∑ turn : Bool, (siteLaw p).real (orientConfig swap turn ⁻¹' E) :=
      Finset.sum_le_sum fun _ _ => measureReal_iUnion_fintype_le _
    _ = 4 * (siteLaw p).real E := by simp [hMp]; ring
    _ = 4 * (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) *
          (siteLaw p).real (representativeExteriorBad s t cutoff) := by
      rw [show (siteLaw p).real E = _ from measureReal_innerArm_inter_representativeExteriorBad_eq hs p cutoff]
      ring
    _ ≤ 4 * (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) *
          (c₀⁻¹ * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*(C.size : ℝ)))) :=
      mul_le_mul_of_nonneg_left
        (measureReal_representativeExteriorBad_le hs ht hlarge C hSides p hBK hc₀ hc₀₁ hBlock h₁ h₂ h₃ henv hRSW)
        (mul_nonneg (by norm_num) measureReal_nonneg)
    _ ≤ 4 * (A * (4*(s : ℝ))^(-armExponent)) *
          (c₀⁻¹ * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*attachmentScale s t))) := by
      refine mul_le_mul (mul_le_mul_of_nonneg_left hOneArm (by norm_num)) ?_ (by positivity)
        (mul_nonneg (by norm_num) (measureReal_nonneg.trans hOneArm))
      exact mul_le_mul_of_nonneg_left
        (Real.exp_le_exp.mpr (neg_le_neg (mul_le_mul_of_nonneg_left hCount
          (mul_nonneg attachmentRate_pos.le (by positivity))))) (inv_nonneg.mpr hc₀.le)
    _ = _ := by ring

#print axioms gridActualCount_eq_terminal_count
#print axioms measureReal_terminal_grid_badEvent_le_FISHER4

end KiwiLean.R404.Triangular
