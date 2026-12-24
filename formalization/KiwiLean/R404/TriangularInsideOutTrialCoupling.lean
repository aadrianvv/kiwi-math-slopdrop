import KiwiLean.R404.TriangularSharedTrialReference
import KiwiLean.R404.TriangularTrialBitRecordCoupling
import KiwiLean.R398.LabeledSubcoupling

/-! R404: actual inside-out one-trial subcoupling, using the existing
Kiwi finite labeled-subcoupling summation. A label is the exact bit
record of the whole new finite annulus, not a purported inward-local
choice of one trial circuit. On any successful matched label, choose
one open surrounding circuit and couple the rest of the exterior
using the checked conditional record factorization. -/

noncomputable section

open Set Relation Function MeasureTheory ProbabilityTheory Filter
open scoped ENNReal NNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def trialPairSuccess (c : Site) (t : ℕ) : Set (Config × Config) :=
  ⋃ C : AnnularCandidate c t, {q | Set.EqOn q.1 q.2 (C.inside)ᶜ ∧
    C.boundary ⊆ openSites q.1 ∧ C.boundary ⊆ openSites q.2}

private theorem measurableSet_trialPairSuccess (c : Site) (t : ℕ) :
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

private def transferInsideRecord (C D : LatticeCycle) (c : Site)
    (hCD : C.filled c ⊆ D.filled c) (I : Set (C.filled c → Bool)) : Set (D.filled c → Bool) :=
  {b | readWithin hCD b ∈ I ∧ C.vertices ⊆ localOpenSites (D.filled c) b}

private theorem wiredArmCondition_transfer (C D : LatticeCycle) (c : Site) (A F : Set Site)
    (hCD : C.filled c ⊆ D.filled c) (I : Set (C.filled c → Bool)) :
    C.wiredArmCondition c A F I =
      D.interiorRecordedArm c A F (transferInsideRecord C D c hCD I) := by
  ext ω
  have he : readWithin hCD (readColors (D.filled c) ω) = readColors (C.filled c) ω := rfl
  have ho : C.vertices ⊆ localOpenSites (D.filled c) (readColors (D.filled c) ω) ↔
      C.vertices ⊆ openSites ω := by
    rw [localOpenSites_read]
    exact ⟨fun h => h.trans inter_subset_left,fun h _ hx => ⟨h hx,hCD (Or.inr hx)⟩⟩
  simp only [LatticeCycle.wiredArmCondition,LatticeCycle.interiorRecordedArm,transferInsideRecord,
    mem_inter_iff,mem_preimage,mem_ofPred_eq,he,ho]

private theorem map_cond_wiredArm_readCommon (p : Set.Icc (0 : ℝ) 1) (C : LatticeCycle)
    {c : Site} {A F S : Set Site} (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c)
    (hFin : (C.filled c).Finite) (I : Set (C.filled c → Bool)) (hS : S ⊆ C.strictExterior c)
    (hPos : siteLaw p (C.wiredArmCondition c A F I) ≠ 0) :
    Measure.map (readColors S) ((siteLaw p)[|C.wiredArmCondition c A F I]) =
      Measure.map (readWithin hS) ((colorsOnLaw (C.strictExterior c) p)[|C.exteriorContinuation c F]) := by
  rw [← C.conditional_exterior_law_of_open_circuit p hA hF hFin I hPos,
    Measure.map_map (measurable_readWithin hS) (measurePreserving_readColors _ p).measurable]
  rfl

private theorem measurableSet_wiredArmCondition (p : Set.Icc (0 : ℝ) 1)
    (C : LatticeCycle) {c : Site} {A F : Set Site}
    (hA : A ⊆ C.inside c) (hF : F ⊆ C.strictExterior c) (hFin : (C.filled c).Finite)
    (I : Set (C.filled c → Bool)) : MeasurableSet (C.wiredArmCondition c A F I) := by
  let _ : Finite (C.filled c) := hFin.to_subtype
  rw [C.wiredArmCondition_eq_cylinder_inter hA hF I]
  exact ((Set.to_countable _).measurableSet.preimage (measurePreserving_readColors _ p).measurable).inter
    ((C.measurableSet_exteriorContinuation c F).preimage (measurePreserving_readColors _ p).measurable)

private theorem annularCandidate_filled_subset {c : Site} {t : ℕ} (C : AnnularCandidate c t) :
    C.val.filled c ⊆ boxAround c t :=
  union_subset C.inside_subset_box C.boundary_subset_box

/-- After two positive inside records with exposed search circuits,
sample one actual new annulus. A successful subcoupling of mass at
least q/K preserves both correct marginals, and its projections are
exact weighted normalized restrictions to full bit atoms of that
annulus. Thus failures can later be tracked at the finite record
level. Neither finding the search circuits nor the iteration is
included as a hypothesis about the outcome of this trial. -/
theorem insideOut_trial_subcoupling (p : Set.Icc (0 : ℝ) 1)
    {R a b : ℝ} (hR : 0 < R) (hab : a < b) (z : PhysicalPlane) (c : Site)
    (C D : LatticeCycle) {r t : ℕ} (ht : 20 ≤ t) (hrt : r ≤ t/4)
    (hC : C.filled c ⊆ boxAround c r) (hD : D.filled c ⊆ boxAround c r)
    {A B : Set Site} (hA : A ⊆ C.inside c) (hB : B ⊆ D.inside c)
    (hCA : locatedDisk R z a ⊆ C.inside c) (hDA : locatedDisk R z a ⊆ D.inside c)
    (hF : Disjoint (locatedExterior R z b) (boxAround c t))
    (I : Set (C.filled c → Bool)) (J : Set (D.filled c → Bool))
    (hPosC : siteLaw p (C.wiredArmCondition c A (locatedExterior R z b) I) ≠ 0)
    (hPosD : siteLaw p (D.wiredArmCondition c B (locatedExterior R z b) J) ≠ 0)
    {K : ℝ≥0} (hK : 1 ≤ K) {q : ℝ≥0∞}
    (hRef : siteLaw p (locatedDiskArm R z a b) ≠ 0)
    (hRatio : siteLaw p {ω | OpenBetween ω (boxAround c (r+1)) (locatedExterior R z b)} ≤
      (K : ℝ≥0∞) * siteLaw p (locatedDiskArm R z a b))
    (hRSW : q ≤ siteLaw p (openSurroundingCircuit c t)) :
    let S := circuitTestBand c t
    let μ₁ := (siteLaw p)[|C.wiredArmCondition c A (locatedExterior R z b) I]
    let μ₂ := (siteLaw p)[|D.wiredArmCondition c B (locatedExterior R z b) J]
    ∃ γ : Measure (Config × Config), ∃ η : Measure (S → Bool),
      IsFiniteMeasure γ ∧ Measure.map Prod.fst γ ≤ μ₁ ∧ Measure.map Prod.snd γ ≤ μ₂ ∧
      γ (trialPairSuccess c t)ᶜ = 0 ∧ (K : ℝ≥0∞)⁻¹*q ≤ γ univ ∧
      Measure.map Prod.fst γ = Measure.sum (fun β : S → Bool =>
        η {β} • (μ₁[|colorRecordAtom S β])) ∧
      Measure.map Prod.snd γ = Measure.sum (fun β : S → Bool =>
        η {β} • (μ₂[|colorRecordAtom S β])) := by
  let S := circuitTestBand c t
  let F := locatedExterior R z b
  let E₁ := C.wiredArmCondition c A F I
  let E₂ := D.wiredArmCondition c B F J
  let μ := siteLaw p
  let μ₁ := μ[|E₁]
  let μ₂ := μ[|E₂]
  let _ : Fintype S := (finite_circuitTestBand c t).fintype
  let _ : Fintype (S → Bool) := Fintype.ofFinite _
  let _ : IsProbabilityMeasure μ₁ := cond_isProbabilityMeasure hPosC
  let _ : IsProbabilityMeasure μ₂ := cond_isProbabilityMeasure hPosD
  have hBoxes : boxAround c r ⊆ boxAround c t := fun _ h =>
    (show latticeDist c _ ≤ r from h).trans (by omega)
  have hCF : F ⊆ C.strictExterior c := fun x hx h => Set.disjoint_left.mp hF hx (hBoxes (hC h))
  have hDF : F ⊆ D.strictExterior c := fun x hx h => Set.disjoint_left.mp hF hx (hBoxes (hD h))
  have hSG : ∀ x ∈ S, x ∉ boxAround c r := by
    intro x hx hr
    have hL : t/2 ≤ latticeDist c x := hx.1
    have hU : latticeDist c x ≤ r := hr
    omega
  have hCS : S ⊆ C.strictExterior c := fun x hx h => hSG x hx (hC h)
  have hDS : S ⊆ D.strictExterior c := fun x hx h => hSG x hx (hD h)
  have hfC : (C.filled c).Finite := (finite_boxAround c r).subset hC
  have hfD : (D.filled c).Finite := (finite_boxAround c r).subset hD
  have hmE₁ : MeasurableSet E₁ := measurableSet_wiredArmCondition p C hA hCF hfC I
  have hmE₂ : MeasurableSet E₂ := measurableSet_wiredArmCondition p D hB hDF hfD J
  obtain ⟨η,hηC,hηD,hMass,_,hGood⟩ := exists_shared_reference_trial_submeasure p hR hab z c C D r
    (fun _ hx => hC (Or.inr hx)) (fun _ hx => hD (Or.inr hx))
    hCA hDA hCF hDF hCS hDS (Subset.rfl : circuitTestBand c t ⊆ S) hK hRef hRatio hRSW
  have hMap₁ : Measure.map (readColors S) μ₁ = _ :=
    map_cond_wiredArm_readCommon p C hA hCF hfC I hCS hPosC
  have hMap₂ : Measure.map (readColors S) μ₂ = _ :=
    map_cond_wiredArm_readCommon p D hB hDF hfD J hDS hPosD
  let Lt := colorRecordAtom S
  let w (β : S → Bool) := η {β}
  have hmβ (β : S → Bool) : MeasurableSet (Lt β) := measurableSet_colorRecordAtom S β
  have hd : Pairwise (Function.onFun Disjoint Lt) := by
    intro a b hab
    exact Set.disjoint_left.mpr fun ω ha hb => hab ((Set.mem_singleton_iff.mp ha).symm.trans (Set.mem_singleton_iff.mp hb))
  have hmRead := (measurePreserving_readColors S p).measurable
  have hη₁ (β : S → Bool) : w β ≤ μ₁ (Lt β) := by
    have h := Measure.le_iff'.mp (hMap₁.symm ▸ hηC) ({β} : Set (S → Bool))
    rwa [Measure.map_apply hmRead (measurableSet_singleton β)] at h
  have hη₂ (β : S → Bool) : w β ≤ μ₂ (Lt β) := by
    have h := Measure.le_iff'.mp (hMap₂.symm ▸ hηD) ({β} : Set (S → Bool))
    rwa [Measure.map_apply hmRead (measurableSet_singleton β)] at h
  have supplier (β : S → Bool) (hw : w β ≠ 0) : ∃ Q : Measure (Config × Config),
      IsProbabilityMeasure Q ∧ MeasurePreserving Prod.fst Q (μ₁[|Lt β]) ∧
      MeasurePreserving Prod.snd Q (μ₂[|Lt β]) ∧ Q (trialPairSuccess c t)ᶜ = 0 := by
    have hβ : β ∈ smallCircuitTrial S c t := by
      by_contra hb
      exact hw (le_antisymm ((measure_mono (show ({β} : Set _) ⊆ (smallCircuitTrial S c t)ᶜ from
        Set.singleton_subset_iff.mpr hb)).trans_eq hGood) bot_le)
    obtain ⟨P,hP⟩ := hβ
    have hCap : boxAround c r ⊆ P.inside := (fun x hx =>
      (P.inner_box_inside ht) ((show latticeDist c x ≤ r from hx).trans hrt))
    have hFill₁ : C.filled c ⊆ P.val.filled c := fun _ h => Or.inl (hCap (hC h))
    have hFill₂ : D.filled c ⊆ P.val.filled c := fun _ h => Or.inl (hCap (hD h))
    have hAP : A ⊆ P.inside := fun _ h => hCap (hC (Or.inl (hA h)))
    have hBP : B ⊆ P.inside := fun _ h => hCap (hD (Or.inl (hB h)))
    have hFP : F ⊆ P.val.strictExterior c := fun x h h' =>
      Set.disjoint_left.mp hF h (annularCandidate_filled_subset P h')
    have hFinP : (P.val.filled c).Finite := (finite_boxAround c t).subset (annularCandidate_filled_subset P)
    have hE₁ := wiredArmCondition_transfer C P.val c A F hFill₁ I
    have hE₂ := wiredArmCondition_transfer D P.val c B F hFill₂ J
    have hPos₁ : μ (E₁ ∩ Lt β) ≠ 0 := by
      intro h
      have hh := ne_zero_of_lt ((pos_iff_ne_zero.mpr hw).trans_le (hη₁ β))
      change (μ[|E₁]) (Lt β) ≠ 0 at hh
      rw [cond_apply hmE₁,h,mul_zero] at hh
      exact hh rfl
    have hPos₂ : μ (E₂ ∩ Lt β) ≠ 0 := by
      intro h
      have hh := ne_zero_of_lt ((pos_iff_ne_zero.mpr hw).trans_le (hη₂ β))
      change (μ[|E₂]) (Lt β) ≠ 0 at hh
      rw [cond_apply hmE₂,h,mul_zero] at hh
      exact hh rfl
    have hg₁ : E₁ = P.val.interiorRecordedArm c A F _ := hE₁
    have hg₂ : E₂ = P.val.interiorRecordedArm c B F _ := hE₂
    rw [hg₁] at hPos₁
    rw [hg₂] at hPos₂
    obtain ⟨Q,hQ,hQ₁,hQ₂,hOk⟩ := P.val.conditional_circuit_coupling_of_shared_bits p hAP hBP hFP
      hFinP (transferInsideRecord C P.val c hFill₁ I) (transferInsideRecord D P.val c hFill₂ J)
      β hP hPos₁ hPos₂
    refine ⟨Q,hQ,?_,?_,?_⟩
    · change MeasurePreserving Prod.fst Q ((μ[|E₁])[|Lt β])
      rw [cond_cond_eq_cond_inter hmE₁ (hmβ β),hg₁]
      exact hQ₁
    · change MeasurePreserving Prod.snd Q ((μ[|E₂])[|Lt β])
      rw [cond_cond_eq_cond_inter hmE₂ (hmβ β),hg₂]
      exact hQ₂
    · exact ae_iff.mp (hOk.mono fun pair hpair => Set.mem_iUnion.mpr ⟨P,hpair⟩)
  obtain ⟨γ,hfin,hγ₁,hγ₂,hγgood,hγmass,hγ₁',hγ₂'⟩ :=
    KiwiLean.R398.matchedLabel_subcoupling μ₁ μ₂ Lt Lt hmβ hmβ hd hd w hη₁ hη₂ _
      (measurableSet_trialPairSuccess c t).compl supplier
  refine ⟨γ,η,hfin,hγ₁,hγ₂,hγgood,?_,hγ₁',hγ₂'⟩
  have hUnion : (⋃ β : S → Bool, ({β} : Set (S → Bool))) = univ := by
    ext β
    simp only [mem_iUnion,mem_singleton_iff,mem_univ,iff_true]
    exact ⟨β,rfl⟩
  have hW : η univ = ∑ β : S → Bool, w β := calc
    η univ = η (⋃ β : S → Bool, ({β} : Set (S → Bool))) := congrArg η hUnion.symm
    _ = ∑' β : S → Bool, η {β} :=
      measure_iUnion (fun _ _ h => Set.disjoint_singleton.mpr h) (fun _ => measurableSet_singleton _)
    _ = _ := tsum_fintype (fun β : S → Bool => η {β})
  rwa [hγmass,← hW]

#print axioms insideOut_trial_subcoupling

end KiwiLean.R404.Triangular
