import KiwiLean.R404.TriangularSearchRecordTransitions

/-! R404: a complete inside-out block with previous fixed inner
records. The two fresh searches can be sampled independently.
Successful search labels invoke the concrete finite-annulus trial,
while the two residual marginals are exact next-box record mixtures.
The block succeeds with probability at least q_search² q_trial/K. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter KiwiLean.R398
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

theorem trialPairSuccess_measurable (c : Site) (t : ℕ) :
    MeasurableSet (trialPairSuccess c t) := by
  apply MeasurableSet.iUnion
  intro C
  have he : {q : Config × Config | Set.EqOn q.1 q.2 (C.inside)ᶜ} =
      ⋂ z : ↥((C.inside)ᶜ), {q | q.1 z.val = q.2 z.val} := by
    ext q
    simp [Set.EqOn]
  have hEq : MeasurableSet {q : Config × Config | Set.EqOn q.1 q.2 (C.inside)ᶜ} := by
    rw [he]
    exact MeasurableSet.iInter fun z => measurableSet_eq_fun
      ((measurable_pi_apply z.val).comp measurable_fst) ((measurable_pi_apply z.val).comp measurable_snd)
  have ho : MeasurableSet {ω : Config | C.boundary ⊆ openSites ω} := by
    have hu : {ω : Config | C.boundary ⊆ openSites ω} =
        ⋂ z : C.boundary, {ω | ω z.val = true} := by
      ext ω
      simp [Set.subset_def,openSites]
    rw [hu]
    exact MeasurableSet.iInter fun z => (measurableSet_singleton true).preimage (measurable_pi_apply z.val)
  exact hEq.inter ((ho.preimage measurable_fst).inter (ho.preimage measurable_snd))

private theorem positive_cond_inter {μ : Measure Config} {E F : Set Config} (hE : MeasurableSet E)
    (h : (μ[|E]) F ≠ 0) : μ (E∩F) ≠ 0 := by
  rw [cond_apply hE] at h
  exact (mul_ne_zero_iff.mp h).2

private theorem atomwise_marginal_sum {μ : Measure Config} [IsFiniteMeasure μ]
    {c : Site} {u L t : ℕ} (ht : L+1 ≤ t) (C : successfulInwardLabels c u L)
    (w : (circuitTestBand c t → Bool) → ℝ≥0∞) :
    Atomwise μ (colorRecordAtom (boxAround c t))
      (Measure.sum fun β : circuitTestBand c t → Bool =>
        w β • ((μ[|successfulInwardLabelEvent C])[|colorRecordAtom (circuitTestBand c t) β])) := by
  apply Atomwise.sum (fun b => measurableSet_colorRecordAtom (boxAround c t) b)
  intro β
  rw [cond_cond_eq_cond_inter (measurableSet_successfulInwardLabelEvent C) (measurableSet_colorRecordAtom _ β)]
  have hC : ReadsColors (boxAround c (L+1)) (successfulInwardLabelEvent C) :=
    inwardCircuitSearch_readsColors_label c u L (some C.val)
  have hBox : boxAround c (L+1) ⊆ boxAround c t := fun _ h => (show latticeDist c _ ≤ L+1 from h).trans ht
  have hβ : circuitTestBand c t ⊆ boxAround c t := Set.inter_subset_right
  exact (Atomwise.cond (fun a => measurableSet_colorRecordAtom (boxAround c t) a)
    ((colorRecordAtom_constant_of_reads hC hBox).inter
      (colorRecordAtom_constant_of_reads (readsColors_colorRecordAtom _ β) hβ))).smul _

/-- One complete block, including the conditional searches, actual
matching trial and correct fine-record residual marginals. -/
theorem insideOut_record_step (p : Set.Icc (0 : ℝ) 1) {R a b : ℝ} (hR : 0 < R) (hab : a < b)
    (z : PhysicalPlane) (c : Site) {u L t : ℕ} (hL : 20 ≤ L) (hu : u ≤ L/4) (hLt : L+1 ≤ t/4)
    {A B : Set Site} (hA : A ⊆ boxAround c u) (hB : B ⊆ boxAround c u)
    (hRefA : locatedDisk R z a ⊆ boxAround c u)
    (hF : Disjoint (locatedExterior R z b) (boxAround c t))
    {U V : Set Site} (hU : U.Finite) (hV : V.Finite)
    (hReadA : ReadsColors U {ω | OpenBetween ω A (locatedExterior R z b)})
    (hReadB : ReadsColors V {ω | OpenBetween ω B (locatedExterior R z b)})
    {K : ℝ≥0} (hK : 1 ≤ K) {qS : ℝ≥0} {qT : ℝ≥0∞}
    (hRef : siteLaw p (locatedDiskArm R z a b) ≠ 0)
    (hRatio : siteLaw p {ω | OpenBetween ω (boxAround c ((L+1)+1)) (locatedExterior R z b)} ≤
      (K : ℝ≥0∞) * siteLaw p (locatedDiskArm R z a b))
    (hSearch : (qS : ℝ) ≤ (siteLaw p).real (openSurroundingCircuit c L))
    (hTrial : qT ≤ siteLaw p (openSurroundingCircuit c t))
    {μ₁ μ₂ : Measure Config}
    (hμ₁ : InsideRecordLaw p {ω | OpenBetween ω A (locatedExterior R z b)} c u μ₁)
    (hμ₂ : InsideRecordLaw p {ω | OpenBetween ω B (locatedExterior R z b)} c u μ₂) :
    ∃ step : RecordStep μ₁ μ₂ (trialPairSuccess c t)ᶜ
      (InsideRecordLaw p {ω | OpenBetween ω A (locatedExterior R z b)} c t)
      (InsideRecordLaw p {ω | OpenBetween ω B (locatedExterior R z b)} c t),
      (qS : ℝ≥0∞)*(qS : ℝ≥0∞)*((K : ℝ≥0∞)⁻¹*qT) ≤ step.matched.law univ := by
  let F := locatedExterior R z b
  let E₁ : Set Config := {ω | OpenBetween ω A F}
  let E₂ : Set Config := {ω | OpenBetween ω B F}
  let S := boxAround c u
  obtain ⟨d₁,hPos₁,hEq₁⟩ := hμ₁
  obtain ⟨d₂,hPos₂,hEq₂⟩ := hμ₂
  let old₁ := E₁ ∩ colorRecordAtom S d₁
  let old₂ := E₂ ∩ colorRecordAtom S d₂
  change μ₁ = (siteLaw p)[|old₁] at hEq₁
  change μ₂ = (siteLaw p)[|old₂] at hEq₂
  let : IsProbabilityMeasure μ₁ := hEq₁.symm ▸ cond_isProbabilityMeasure hPos₁
  let : IsProbabilityMeasure μ₂ := hEq₂.symm ▸ cond_isProbabilityMeasure hPos₂
  let T := boxAround c t
  let Lbl := successfulInwardLabels c u L
  let _ : Fintype Lbl := Fintype.ofFinite _
  let Ev : Lbl → Set Config := successfulInwardLabelEvent
  have hEv : ∀ i : Lbl, MeasurableSet (Ev i) := measurableSet_successfulInwardLabelEvent
  have hOld₁ : MeasurableSet old₁ :=
    (measurableSet_openBetween _ _).inter (measurableSet_colorRecordAtom _ _)
  have hOld₂ : MeasurableSet old₂ :=
    (measurableSet_openBetween _ _).inter (measurableSet_colorRecordAtom _ _)
  have hFarBox : boxAround c (L+1) ⊆ T := fun _ h => (show latticeDist c _ ≤ L+1 from h).trans (by omega)
  have hFresh : Disjoint S (circuitTestBand c L) := by
    apply Set.disjoint_left.mpr
    intro x h₁ h₂
    have h₁' : latticeDist c x ≤ u := h₁
    have h₂' : L/2 ≤ latticeDist c x := h₂.1
    omega
  have hEi (X : Set Site) : IncreasingColors {ω | OpenBetween ω X F} := by
    rintro ω ν ⟨x,hx,y,hy,hw⟩ he
    exact ⟨x,hx,y,hy,hw.mono (show openSites ν ⊆ openSites ω from fun i => he i)⟩
  have hMass₁ : (qS : ℝ≥0∞) ≤ μ₁ (⋃ i : Lbl, Ev i) := by
    have hSearch₁ := conditional_inwardCircuitSearch_success_lower p hL hu (finite_boxAround c u)
      hU hFresh d₁ hReadA (hEi A) hPos₁
    apply (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (measure_ne_top μ₁ _)).mp
    rw [ENNReal.coe_toReal,← measureReal_def,hEq₁,iUnion_successfulInwardLabelEvent]
    exact hSearch.trans hSearch₁
  have hMass₂ : (qS : ℝ≥0∞) ≤ μ₂ (⋃ i : Lbl, Ev i) := by
    have hSearch₂ := conditional_inwardCircuitSearch_success_lower p hL hu (finite_boxAround c u)
      hV hFresh d₂ hReadB (hEi B) hPos₂
    apply (ENNReal.toReal_le_toReal ENNReal.coe_ne_top (measure_ne_top μ₂ _)).mp
    rw [ENNReal.coe_toReal,← measureReal_def,hEq₂,iUnion_successfulInwardLabelEvent]
    exact hSearch.trans hSearch₂
  have supplier (i j : Lbl) (hi : μ₁ (Ev i) ≠ 0) (hj : μ₂ (Ev j) ≠ 0) :
      ∃ H : Subcouples (μ₁[|Ev i]) (μ₂[|Ev j]) (trialPairSuccess c t)ᶜ,
        (K : ℝ≥0∞)⁻¹*qT ≤ H.law univ ∧
        Atomwise μ₁ (colorRecordAtom T) (H.law.map Prod.fst) ∧
        Atomwise μ₂ (colorRecordAtom T) (H.law.map Prod.snd) := by
    obtain ⟨hiA,hiBox,I,hiEq⟩ := exists_wiredArmCondition_of_search_label (show u ≤ L by omega)
      hA (Subset.rfl : S ⊆ boxAround c u) d₁ i (F := F)
    obtain ⟨hjB,hjBox,J,hjEq⟩ := exists_wiredArmCondition_of_search_label (show u ≤ L by omega)
      hB (Subset.rfl : S ⊆ boxAround c u) d₂ j (F := F)
    change old₁∩Ev i = i.val.wiredArmCondition c A F I at hiEq
    change old₂∩Ev j = j.val.wiredArmCondition c B F J at hjEq
    have hPosI : (siteLaw p) (i.val.wiredArmCondition c A F I) ≠ 0 := by
      rw [hEq₁] at hi
      exact hiEq ▸ positive_cond_inter hOld₁ hi
    have hPosJ : (siteLaw p) (j.val.wiredArmCondition c B F J) ≠ 0 := by
      rw [hEq₂] at hj
      exact hjEq ▸ positive_cond_inter hOld₂ hj
    have hRefI : locatedDisk R z a ⊆ i.val.inside c := by
      obtain ⟨ω,hω⟩ := i.property
      have hh := (inwardCircuitSearch_some_spec hω).2.2.2.1
      exact hRefA.trans ((innerBox_subset_localWiredClosed (show u ≤ L by omega) ω).trans hh)
    have hRefJ : locatedDisk R z a ⊆ j.val.inside c := by
      obtain ⟨ω,hω⟩ := j.property
      have hh := (inwardCircuitSearch_some_spec hω).2.2.2.1
      exact hRefA.trans ((innerBox_subset_localWiredClosed (show u ≤ L by omega) ω).trans hh)
    obtain ⟨γ,η,hFin,hγ₁,hγ₂,hγbad,hγmass,hγ₁',hγ₂'⟩ :=
      insideOut_trial_subcoupling p hR hab z c i.val j.val
        (show 20 ≤ t by omega) hLt hiBox hjBox hiA hjB hRefI hRefJ hF I J hPosI hPosJ hK hRef hRatio hTrial
    have hCond₁ : μ₁[|Ev i] = (siteLaw p)[|i.val.wiredArmCondition c A F I] := by
      rw [hEq₁,cond_cond_eq_cond_inter hOld₁ (hEv i),hiEq]
    have hCond₂ : μ₂[|Ev j] = (siteLaw p)[|j.val.wiredArmCondition c B F J] := by
      rw [hEq₂,cond_cond_eq_cond_inter hOld₂ (hEv j),hjEq]
    rw [← hCond₁] at hγ₁ hγ₁'
    rw [← hCond₂] at hγ₂ hγ₂'
    refine ⟨⟨γ,hFin,hγ₁,hγ₂,hγbad⟩,hγmass,?_,?_⟩
    · change Atomwise μ₁ (colorRecordAtom T) (γ.map Prod.fst)
      rw [hγ₁']
      exact atomwise_marginal_sum (show L+1 ≤ t by omega) i (fun β => η {β})
    · change Atomwise μ₂ (colorRecordAtom T) (γ.map Prod.snd)
      rw [hγ₂']
      exact atomwise_marginal_sum (show L+1 ≤ t by omega) j (fun β => η {β})
  obtain ⟨γ,hMass,hAtom₁,hAtom₂⟩ := sum_pair_subcouples μ₁ μ₂ Ev Ev hEv hEv
    disjoint_successfulInwardLabelEvent disjoint_successfulInwardLabelEvent
    (measurableSet_colorRecordAtom T) (measurableSet_colorRecordAtom T)
    (trialPairSuccess_measurable c t).compl ((K : ℝ≥0∞)⁻¹*qT) supplier
  obtain ⟨N₁,hN₁⟩ := insideRecordLaw_residual_mixture p (measurableSet_openBetween _ _)
    (show u ≤ t by omega) ⟨d₁,hPos₁,hEq₁⟩ _ γ.left hAtom₁
  obtain ⟨N₂,hN₂⟩ := insideRecordLaw_residual_mixture p (measurableSet_openBetween _ _)
    (show u ≤ t by omega) ⟨d₂,hPos₂,hEq₂⟩ _ γ.right hAtom₂
  refine ⟨⟨γ,N₁,N₂,hN₁,hN₂⟩,?_⟩
  exact (mul_le_mul' (mul_le_mul' hMass₁ hMass₂) le_rfl).trans hMass

#print axioms insideOut_record_step

end KiwiLean.R404.Triangular
