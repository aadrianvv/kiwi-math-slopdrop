import KiwiLean.R404.TriangularCircuitReferenceOverlap
import KiwiLean.R404.TriangularAnnularTrialsHarris
import KiwiLean.R404.TriangularEuclideanArmConditioning

/-! R404 PROOF §3: after two interior search circuits have been
identified, their exterior trial-record laws really have a common
subprobability of mass at least the ordinary RSW lower bound divided
by the ordinary annular-arm comparison constant. The common mass is
supported on a literal open surrounding circuit in the trial annulus.
This is the single overlap bound, not an iteration of adaptive search. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def locatedDiskArm (R : ℝ) (z : PhysicalPlane) (a b : ℝ) : Set Config :=
  {ω | OpenBetween ω (locatedDisk R z a) (locatedExterior R z b)}

theorem readsColors_locatedDiskArm {R a b : ℝ} (hR : 0 < R) (z : PhysicalPlane) (hab : a < b) :
    ReadsColors (locatedDisk R z (b+R⁻¹)) (locatedDiskArm R z a b) := by
  intro ω ω' he
  have hh (x : locatedDisk R z a) : ω ∈ locatedPointArm R x.val z b ↔ ω' ∈ locatedPointArm R x.val z b :=
    readsColors_locatedPointArm hR ((show dist (scaledEquilateral R x.val) z ≤ a from x.property).trans_lt hab) he
  constructor
  · rintro ⟨x,hx,y,hy,hw⟩
    obtain ⟨u,hu,v,hv,hvW⟩ := (hh ⟨x,hx⟩).mp ⟨x,Set.mem_singleton _,y,hy,hw⟩
    have hu' : u = x := Set.mem_singleton_iff.mp hu
    exact ⟨u,hu'.symm ▸ hx,v,hv,hvW⟩
  · rintro ⟨x,hx,y,hy,hw⟩
    obtain ⟨u,hu,v,hv,hvW⟩ := (hh ⟨x,hx⟩).mpr ⟨x,Set.mem_singleton _,y,hy,hw⟩
    have hu' : u = x := Set.mem_singleton_iff.mp hu
    exact ⟨u,hu'.symm ▸ hx,v,hv,hvW⟩

theorem locatedDiskArm_increasing (R : ℝ) (z : PhysicalPlane) (a b : ℝ) :
    IncreasingColors (locatedDiskArm R z a b) := by
  rintro ω ω' ⟨x,hx,y,hy,hw⟩ he
  exact ⟨x,hx,y,hy,hw.mono (show openSites ω' ⊆ openSites ω from fun i => he i)⟩

theorem measurableSet_smallCircuitTrial (S : Set Site) (x : Site) (t : ℕ) :
    MeasurableSet (smallCircuitTrial S x t) := by
  have he : smallCircuitTrial S x t =
      ⋃ C : AnnularCandidate x t, ⋂ u : C.boundary, {b | u.val ∈ localOpenSites S b} := by
    ext b
    simp [smallCircuitTrial,Set.subset_def]
  rw [he]
  refine MeasurableSet.iUnion fun C => MeasurableSet.iInter fun u => ?_
  by_cases hu : u.val ∈ S
  · have hh : {b : S → Bool | u.val ∈ localOpenSites S b} = {b | b ⟨u.val,hu⟩ = true} := by
      ext b
      exact ⟨fun ⟨hu',hb⟩ => hb,fun hb => ⟨hu,hb⟩⟩
    rw [hh]
    exact (measurableSet_singleton true).preimage (measurable_pi_apply (⟨u.val,hu⟩ : S))
  · have hh : {b : S → Bool | u.val ∈ localOpenSites S b} = ∅ := by
      simp [localOpenSites,hu]
    rw [hh]
    exact MeasurableSet.empty

theorem openSurroundingCircuit_eq_preimage_smallCircuitTrial {S : Set Site} {x : Site} {t : ℕ}
    (hS : circuitTestBand x t ⊆ S) :
    openSurroundingCircuit x t = readColors S ⁻¹' smallCircuitTrial S x t := by
  ext ω
  simp only [openSurroundingCircuit,smallCircuitTrial,mem_preimage,mem_ofPred_eq,localOpenSites_read]
  constructor
  · rintro ⟨C,hC⟩
    exact ⟨C,fun _ hz => ⟨hC hz,hS ⟨C.boundary_lower hz,C.boundary_subset_box hz⟩⟩⟩
  · rintro ⟨C,hC⟩
    exact ⟨C,hC.trans inter_subset_left⟩

private theorem probability_good_given_increasing_readsColors (p : Set.Icc (0 : ℝ) 1)
    {A B : Set Config} {S T : Set Site} (hS : S.Finite) (hT : T.Finite)
    (hA : ReadsColors S A) (hB : ReadsColors T B) (hAi : IncreasingColors A) (hBi : IncreasingColors B)
    (hPos : siteLaw p A ≠ 0) :
    siteLaw p B ≤ ((siteLaw p)[|A]) B := by
  let μ := siteLaw p
  have ha := siteLaw_finite_harris p hS hT hA hB hAi hBi
  have hE : μ A * μ B ≤ μ (A∩B) := by
    apply (ENNReal.toReal_le_toReal (ENNReal.mul_ne_top (measure_ne_top μ A) (measure_ne_top μ B))
      (measure_ne_top μ (A∩B))).mp
    rwa [ENNReal.toReal_mul]
  rw [cond_apply (hA.measurableSet hS)]
  calc
    _ = (μ A)⁻¹*(μ A*μ B) := (ENNReal.inv_mul_cancel_left hPos (measure_ne_top μ A)).symm
    _ ≤ _ := mul_le_mul' le_rfl hE

/-- Literal quantitative overlap of two prospective exterior trial
records under the actual near-critical triangular site law. The
ordinary arm-comparison input is between the fixed reference source
disk and the two enclosing-box annular starts. The only other
probability hypothesis is one unconditioned RSW trial lower bound. -/
theorem exists_shared_reference_trial_submeasure (p : Set.Icc (0 : ℝ) 1)
    {R a b : ℝ} (hR : 0 < R) (hab : a < b) (z : PhysicalPlane) (c : Site)
    (C D : LatticeCycle) (r : ℕ) (hC : C.vertices ⊆ boxAround c r) (hD : D.vertices ⊆ boxAround c r)
    (hCA : locatedDisk R z a ⊆ C.inside c) (hDA : locatedDisk R z a ⊆ D.inside c)
    (hCF : locatedExterior R z b ⊆ C.strictExterior c)
    (hDF : locatedExterior R z b ⊆ D.strictExterior c)
    {S : Set Site} (hCS : S ⊆ C.strictExterior c) (hDS : S ⊆ D.strictExterior c)
    {t : ℕ} (hTrial : circuitTestBand c t ⊆ S)
    {K : ℝ≥0} (hK : 1 ≤ K) {q : ℝ≥0∞}
    (hPos : siteLaw p (locatedDiskArm R z a b) ≠ 0)
    (hRatio : siteLaw p {ω | OpenBetween ω (boxAround c (r+1)) (locatedExterior R z b)} ≤
      (K : ℝ≥0∞) * siteLaw p (locatedDiskArm R z a b))
    (hRSW : q ≤ siteLaw p (openSurroundingCircuit c t)) :
    ∃ η : Measure (S → Bool),
      η ≤ Measure.map (readWithin hCS) ((colorsOnLaw (C.strictExterior c) p)[|C.exteriorContinuation c (locatedExterior R z b)]) ∧
      η ≤ Measure.map (readWithin hDS) ((colorsOnLaw (D.strictExterior c) p)[|D.exteriorContinuation c (locatedExterior R z b)]) ∧
      (K : ℝ≥0∞)⁻¹*q ≤ η univ ∧ η univ ≤ 1 ∧ η (smallCircuitTrial S c t)ᶜ = 0 := by
  let μ := siteLaw p
  let A := locatedDiskArm R z a b
  let T := smallCircuitTrial S c t
  let ρ := Measure.map (readColors S) (μ[|A])
  let η := (K : ℝ≥0∞)⁻¹ • ρ.restrict T
  have hMeT := measurableSet_smallCircuitTrial S c t
  have hEq := openSurroundingCircuit_eq_preimage_smallCircuitTrial hTrial
  have hm := (measurePreserving_readColors S p).measurable
  have hρ : IsProbabilityMeasure ρ := (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr
    (cond_isProbabilityMeasure hPos)
  have hη : η ≤ (K : ℝ≥0∞)⁻¹ • ρ := by
    apply Measure.le_iff'.mpr
    intro W
    simpa only [η,Measure.smul_apply,smul_eq_mul] using
      (mul_le_mul' le_rfl (Measure.le_iff'.mp Measure.restrict_le_self W) :
        (K : ℝ≥0∞)⁻¹ * ρ.restrict T W ≤ (K : ℝ≥0∞)⁻¹ * ρ W)
  have hGood : q ≤ ρ T := by
    rw [show ρ = Measure.map (readColors S) (μ[|A]) from rfl,Measure.map_apply hm hMeT,← hEq]
    exact hRSW.trans (probability_good_given_increasing_readsColors p (finite_locatedDisk hR z _)
      (finite_circuitTestBand c t) (readsColors_locatedDiskArm hR z hab)
      (readsColors_openSurroundingCircuit c t) (locatedDiskArm_increasing R z a b)
      (openSurroundingCircuit_increasing c t) hPos)
  refine ⟨η,hη.trans (C.reference_exterior_submeasure_of_annularArm_ratio p hC hCA hCF hCS hRatio),
    hη.trans (D.reference_exterior_submeasure_of_annularArm_ratio p hD hDA hDF hDS hRatio),?_,?_,?_⟩
  · change (K : ℝ≥0∞)⁻¹*q ≤ ((K : ℝ≥0∞)⁻¹ • ρ.restrict T) univ
    rw [Measure.smul_apply,smul_eq_mul,Measure.restrict_apply MeasurableSet.univ,univ_inter]
    exact mul_le_mul' le_rfl hGood
  · refine (Measure.le_iff'.mp hη univ).trans ?_
    have hK' : (1 : ℝ≥0∞) ≤ (K : ℝ≥0∞) := by exact_mod_cast hK
    rw [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one]
    simpa using ENNReal.inv_le_inv' hK'
  · change ((K : ℝ≥0∞)⁻¹ • ρ.restrict T) Tᶜ = 0
    rw [Measure.smul_apply,Measure.restrict_apply hMeT.compl,compl_inter_self,measure_empty,smul_zero]

#print axioms exists_shared_reference_trial_submeasure

end KiwiLean.R404.Triangular
