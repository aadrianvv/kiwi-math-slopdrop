import KiwiLean.R404.TriangularWiredCircuitCoupling

/-! R404: once two trial records match, all newer information
outside the selected trial circuit is also common. The interior
records may differ. The exact conditional coupling preserves this
full shared bit record and couples all farther exterior bits. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def colorRecordAtom (S : Set Site) (b : S → Bool) : Set Config :=
  readColors S ⁻¹' {b}

theorem mem_colorRecordAtom_iff {S : Set Site} {b : S → Bool} {ω : Config} :
    ω ∈ colorRecordAtom S b ↔ ∀ x : S, ω x.val = b x :=
  ⟨fun h => congrFun (Set.mem_singleton_iff.mp h),fun h => Set.mem_singleton_iff.mpr (funext h)⟩

theorem measurableSet_colorRecordAtom (S : Set Site) (b : S → Bool) :
    MeasurableSet (colorRecordAtom S b) :=
  (measurableSet_singleton b).preimage (Measurable.of_eval fun x => measurable_pi_apply x.val)

theorem openSites_of_localOpenSites_record {S : Set Site} {b : S → Bool} {ω : Config}
    (hω : ω ∈ colorRecordAtom S b) : localOpenSites S b ⊆ openSites ω := by
  rintro x ⟨hxS,hx⟩
  exact ((mem_colorRecordAtom_iff.mp hω) ⟨x,hxS⟩).trans hx

private def recordMask (T : Set Site) {S : Set Site} (b : S → Bool) : Set (T → Bool) :=
  {u | ∀ x : S, ∀ hx : x.val ∈ T, u ⟨x.val,hx⟩ = b x}

private theorem measurableSet_recordMask (T : Set Site) {S : Set Site} (b : S → Bool) :
    MeasurableSet (recordMask T b) := by
  have he : recordMask T b = ⋂ x : S, ⋂ hx : x.val ∈ T, {u | u ⟨x.val,hx⟩ = b x} := by
    ext u
    simp [recordMask]
  rw [he]
  exact MeasurableSet.iInter fun x => MeasurableSet.iInter fun hx =>
    (measurableSet_singleton (b x)).preimage (measurable_pi_apply (⟨x.val,hx⟩ : T))

private theorem colorRecordAtom_eq_split (T : Set Site) {S : Set Site} (b : S → Bool) :
    colorRecordAtom S b = readColors T ⁻¹' recordMask T b ∩ readColors Tᶜ ⁻¹' recordMask Tᶜ b := by
  ext ω
  rw [mem_colorRecordAtom_iff]
  constructor
  · intro h
    exact ⟨fun x _ => h x,fun x _ => h x⟩
  · rintro ⟨h₁,h₂⟩ x
    by_cases hx : x.val ∈ T
    · exact h₁ x hx
    · exact h₂ x hx

namespace LatticeCycle

variable (C : LatticeCycle)

def interiorRecordedArm (c : Site) (A F : Set Site) (I : Set (C.filled c → Bool)) : Set Config :=
  readColors (C.filled c) ⁻¹' I ∩ {ω | OpenBetween ω A F}

private theorem recordedArm_inter_colorAtom_eq {c : Site} {A F S : Set Site} {b : S → Bool}
    (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c)
    (hWhite : C.vertices ⊆ localOpenSites S b) (I : Set (C.filled c → Bool)) :
    C.interiorRecordedArm c A F I ∩ colorRecordAtom S b =
      readColors (C.filled c) ⁻¹' (C.insideRecordAttached c A I ∩ recordMask (C.filled c) b) ∩
      readColors (C.strictExterior c) ⁻¹' (C.exteriorContinuation c F ∩ recordMask (C.strictExterior c) b) := by
  have hE : C.interiorRecordedArm c A F I ∩ colorRecordAtom S b =
      C.wiredArmCondition c A F I ∩ colorRecordAtom S b := by
    ext ω
    constructor
    · rintro ⟨⟨hI,hA'⟩,hB⟩
      exact ⟨⟨⟨hI,hWhite.trans (openSites_of_localOpenSites_record hB)⟩,hA'⟩,hB⟩
    · rintro ⟨⟨⟨hI,_⟩,hA'⟩,hB⟩
      exact ⟨⟨hI,hA'⟩,hB⟩
  rw [hE,C.wiredArmCondition_eq_cylinder_inter hA hF, colorRecordAtom_eq_split (C.filled c)]
  change (_ ∩ _) ∩ (_ ∩ readColors (C.strictExterior c) ⁻¹' recordMask (C.strictExterior c) b) = _
  rw [preimage_inter,preimage_inter]
  ac_rfl

/-- Two laws may have completely different old interior records,
but after the same finite trial record exposes an open circuit,
the full laws can be coupled to agree about every exterior bit.
In particular, bits revealed beyond that circuit by the finite
trial already agree and do not spoil the conditional factorization. -/
theorem conditional_circuit_coupling_of_shared_bits (p : Set.Icc (0 : ℝ) 1)
    {c : Site} {A B F S : Set Site} (hA : A ⊆ C.inside c) (hB : B ⊆ C.inside c)
    (hF : F ⊆ C.strictExterior c) (hFin : (C.filled c).Finite)
    (I J : Set (C.filled c → Bool)) (b : S → Bool) (hWhite : C.vertices ⊆ localOpenSites S b)
    (hPosI : siteLaw p (C.interiorRecordedArm c A F I ∩ colorRecordAtom S b) ≠ 0)
    (hPosJ : siteLaw p (C.interiorRecordedArm c B F J ∩ colorRecordAtom S b) ≠ 0) :
    ∃ γ : Measure (Config × Config), IsProbabilityMeasure γ ∧
      MeasurePreserving Prod.fst γ ((siteLaw p)[|C.interiorRecordedArm c A F I ∩ colorRecordAtom S b]) ∧
      MeasurePreserving Prod.snd γ ((siteLaw p)[|C.interiorRecordedArm c B F J ∩ colorRecordAtom S b]) ∧
      ∀ᵐ q ∂γ, Set.EqOn q.1 q.2 (C.inside c)ᶜ ∧
        C.vertices ⊆ openSites q.1 ∧ C.vertices ⊆ openSites q.2 := by
  let _ : Finite (C.filled c) := hFin.to_subtype
  let μ := siteLaw p
  let E := C.interiorRecordedArm c A F I ∩ colorRecordAtom S b
  let G := C.interiorRecordedArm c B F J ∩ colorRecordAtom S b
  let T := C.exteriorContinuation c F ∩ recordMask (C.strictExterior c) b
  let L₁ := C.insideRecordAttached c A I ∩ recordMask (C.filled c) b
  let L₂ := C.insideRecordAttached c B J ∩ recordMask (C.filled c) b
  have hEqE : E = readColors (C.filled c) ⁻¹' L₁ ∩ readColors (C.strictExterior c) ⁻¹' T :=
    C.recordedArm_inter_colorAtom_eq hA hF hWhite I
  have hEqG : G = readColors (C.filled c) ⁻¹' L₂ ∩ readColors (C.strictExterior c) ⁻¹' T :=
    C.recordedArm_inter_colorAtom_eq hB hF hWhite J
  have hMe₁ : MeasurableSet L₁ := (Set.to_countable _).measurableSet
  have hMe₂ : MeasurableSet L₂ := (Set.to_countable _).measurableSet
  have hT : MeasurableSet T := (C.measurableSet_exteriorContinuation c F).inter (measurableSet_recordMask _ b)
  have hMeG : MeasurableSet G := by
    rw [hEqG]
    exact (hMe₂.preimage (measurePreserving_readColors _ p).measurable).inter
      (hT.preimage (measurePreserving_readColors _ p).measurable)
  have hMeE : MeasurableSet E := by
    rw [hEqE]
    exact (hMe₁.preimage (measurePreserving_readColors _ p).measurable).inter
      (hT.preimage (measurePreserving_readColors _ p).measurable)
  have hI : μ E ≠ 0 := hPosI
  have hJ : μ G ≠ 0 := hPosJ
  rw [hEqE] at hI
  rw [hEqG] at hJ
  obtain ⟨γ,hProb,hFirst,hSecond,hAgree⟩ := conditional_two_block_coupling (C.filled c) p hMe₁ hMe₂ hT hI hJ
  change MeasurePreserving Prod.fst γ (μ[|readColors (C.filled c) ⁻¹' L₁ ∩
    readColors (C.strictExterior c) ⁻¹' T]) at hFirst
  change MeasurePreserving Prod.snd γ (μ[|readColors (C.filled c) ⁻¹' L₂ ∩
    readColors (C.strictExterior c) ⁻¹' T]) at hSecond
  rw [← hEqE] at hFirst
  rw [← hEqG] at hSecond
  have hL : ∀ᵐ q ∂γ, q.1 ∈ E :=
    hFirst.quasiMeasurePreserving.ae (ae_cond_mem (μ := μ) hMeE)
  have hR : ∀ᵐ q ∂γ, q.2 ∈ G :=
    hSecond.quasiMeasurePreserving.ae (ae_cond_mem (μ := μ) hMeG)
  refine ⟨γ,hProb,hFirst,hSecond,?_⟩
  filter_upwards [hAgree,hL,hR] with q he hle hre
  have hOp₁ : C.vertices ⊆ openSites q.1 := hWhite.trans (openSites_of_localOpenSites_record hle.2)
  have hOp₂ : C.vertices ⊆ openSites q.2 := hWhite.trans (openSites_of_localOpenSites_record hre.2)
  refine ⟨?_,hOp₁,hOp₂⟩
  intro a ha
  by_cases ht : a ∈ C.vertices
  · exact (hOp₁ ht).trans (hOp₂ ht).symm
  · exact he (show a ∈ (C.filled c)ᶜ from fun h => h.elim ha ht)

end LatticeCycle

#print axioms LatticeCycle.conditional_circuit_coupling_of_shared_bits

end KiwiLean.R404.Triangular
