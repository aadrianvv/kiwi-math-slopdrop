import KiwiLean.R404.TriangularRepresentativeAttachment
import KiwiLean.R404.TriangularRepresentativeBK

/-! R404: outer failure probability for the literal selected circuit
count, summed over canonical lower representatives. The event is
read strictly outside the inner arm box; independence and the
weighted representative sum are actual measure identities. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

open RectangleCrossing

theorem RectangleCrossing.representative_iff_of_agrees_outsideInner {s : ℕ}
    (r : RectangleCrossing s) (hs : 0 < s) {ω ω' : Config}
    (h : Set.EqOn ω ω' (outsideInner (4*s))) :
    ω ∈ r.representativeEvent ↔ ω' ∈ r.representativeEvent := by
  have he (v : RectangleCrossing s) : v.allOpen ω ↔ v.allOpen ω' :=
    ⟨fun ho _ hx => (h (v.vertices_subset_outsideInner hs hx)).symm.trans (ho hx),
      fun ho _ hx => (h (v.vertices_subset_outsideInner hs hx)).trans (ho hx)⟩
  have he' : (∃ v : RectangleCrossing s, r.lowerCompetitor v ∧ v.allOpen ω) ↔
      (∃ v : RectangleCrossing s, r.lowerCompetitor v ∧ v.allOpen ω') :=
    ⟨fun ⟨v,hv,ho⟩ => ⟨v,hv,(he v).mp ho⟩,fun ⟨v,hv,ho⟩ => ⟨v,hv,(he v).mpr ho⟩⟩
  change (r.allOpen ω ∧ ¬ _) ↔ (r.allOpen ω' ∧ ¬ _)
  rw [he r,he']

def representativeExteriorBad (s t : ℕ) [Fact (0 < t)] (cutoff : ℝ) : Set Config :=
  ⋃ T : CrossingTrace s, (canonicalCrossing T).representativeEvent ∩
    {ω | gridAttachmentCountFrom (R := 4*s) (t := t) ((canonicalCrossing T).path 0) ω ≤ cutoff}

theorem measurableSet_representativeExteriorBad (s t : ℕ) [Fact (0 < t)] (cutoff : ℝ) :
    MeasurableSet (representativeExteriorBad s t cutoff) :=
  MeasurableSet.iUnion fun T => (canonicalCrossing T).measurableSet_representativeEvent.inter
    (measurableSet_le (measurable_gridAttachmentCountFrom ((canonicalCrossing T).path 0)) measurable_const)

theorem representativeExteriorBad_iff_of_agrees_outsideInner {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (cutoff : ℝ) {ω ω' : Config} (h : Set.EqOn ω ω' (outsideInner (4*s))) :
    ω ∈ representativeExteriorBad s t cutoff ↔ ω' ∈ representativeExteriorBad s t cutoff := by
  have he (T : CrossingTrace s) :=
    (canonicalCrossing T).representative_iff_of_agrees_outsideInner hs h
  have hc (T : CrossingTrace s) :=
    gridAttachmentCountFrom_eq_of_agrees_outer (R := 4*s) (t := t) (by omega) h ((canonicalCrossing T).path 0)
  simp only [representativeExteriorBad,mem_iUnion,mem_inter_iff,mem_ofPred_eq,he,hc]

theorem exists_read_of_representativeExteriorBad {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (cutoff : ℝ) :
    ∃ B : Set (outsideInner (4*s) → Bool), MeasurableSet B ∧
      representativeExteriorBad s t cutoff = readColors (outsideInner (4*s)) ⁻¹' B := by
  let U := outsideInner (4*s)
  let paste (b : U → Bool) : Config := fun x => if h : x ∈ U then b ⟨x,h⟩ else false
  let B := paste ⁻¹' representativeExteriorBad s t cutoff
  have hm : Measurable paste := by
    apply Measurable.of_eval
    intro x
    by_cases h : x ∈ U
    · simp only [paste,dite_eq_left h]
      exact measurable_pi_apply _
    · simp only [paste,dite_eq_right h]
      exact measurable_const
  refine ⟨B,(measurableSet_representativeExteriorBad s t cutoff).preimage hm,?_⟩
  ext ω
  have hh : Set.EqOn ω (paste (readColors U ω)) U := by
    intro x hx
    rw [show paste (readColors U ω) x = ω x by simp only [paste,dite_eq_left hx,readColors]]
  exact representativeExteriorBad_iff_of_agrees_outsideInner hs cutoff hh

theorem boxInner_disjoint_outsideInner (R : ℕ) :
    Disjoint (boxAround 0 (R/10)) (outsideInner R) := by
  apply Set.disjoint_left.mpr
  intro x hx h'
  change siteRadius (x-0) ≤ R/10 at hx
  rw [sub_zero] at hx
  change R < 10*siteRadius x at h'
  omega

theorem measureReal_innerArm_inter_representativeExteriorBad_eq {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (p : Set.Icc (0 : ℝ) 1) (cutoff : ℝ) :
    (siteLaw p).real (fullPlaneArm 0 ((4*s)/10) ∩ representativeExteriorBad s t cutoff) =
      (siteLaw p).real (fullPlaneArm 0 ((4*s)/10)) *
        (siteLaw p).real (representativeExteriorBad s t cutoff) := by
  obtain ⟨B,hB,he⟩ := exists_read_of_representativeExteriorBad (t := t) hs cutoff
  have hindep := iIndepFun.indepFun_set (boxAround 0 ((4*s)/10)) (outsideInner (4*s))
    (boxInner_disjoint_outsideInner (4*s)) (independent_site_bits p) (fun z => measurable_pi_apply z)
  rw [he,fullPlaneArm_eq_preimage_box]
  simp only [measureReal_def,← ENNReal.toReal_mul]
  apply congrArg ENNReal.toReal
  exact hindep.meas_inter ⟨_,measurableSet_localBoxArm 0 ((4*s)/10),rfl⟩ ⟨B,hB,rfl⟩

theorem measureReal_representativeExteriorBad_le {s t : ℕ} [Fact (0 < t)]
    (hs : 0 < s) (ht : 20 ≤ t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (hSides : CrosscutTwoSides s) (p : Set.Icc (0 : ℝ) 1) (hBK : HorizontalCrossingBK s p)
    {c₀ c₁ c₂ c₃ : ℝ} (hc₀ : 0 < c₀) (hc₀₁ : c₀ ≤ 1) (hBlock : c₀ ≤ (siteLaw p).real (closedVerticalCrossing s))
    (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (hRSW : ∀ T : CrossingTrace s, (canonicalCrossing T).PreparedRSW Fact.out hlarge C p c₁ c₂ c₃) :
    (siteLaw p).real (representativeExteriorBad s t ((c₁*c₂*c₃/2)*(C.size : ℝ))) ≤
      c₀⁻¹ * Real.exp (-(attachmentRate*(c₁*c₂*c₃)*(C.size : ℝ))) := by
  let cutoff := (c₁*c₂*c₃/2)*(C.size : ℝ)
  let q := Real.exp (-(attachmentRate*(c₁*c₂*c₃)*(C.size : ℝ)))
  calc
    _ ≤ ∑ T : CrossingTrace s, (siteLaw p).real ((canonicalCrossing T).representativeEvent ∩
        {ω | gridAttachmentCountFrom (R := 4*s) (t := t) ((canonicalCrossing T).path 0) ω ≤ cutoff}) :=
      measureReal_iUnion_fintype_le _
    _ ≤ ∑ T : CrossingTrace s, (siteLaw p).real (canonicalCrossing T).representativeEvent * q :=
      Finset.sum_le_sum fun T _ => (canonicalCrossing T).weighted_representative_attachment_failure
        ht hlarge C p h₁ h₂ h₃ henv (hRSW T)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right
        (total_representative_mass_le_inv_closed hs hSides p hBK hc₀ hc₀₁ hBlock) (Real.exp_pos _).le

#print axioms exists_read_of_representativeExteriorBad
#print axioms measureReal_innerArm_inter_representativeExteriorBad_eq
#print axioms measureReal_representativeExteriorBad_le

end KiwiLean.R404.Triangular
