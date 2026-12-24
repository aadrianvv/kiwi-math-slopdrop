import KiwiLean.R404.TriangularRepresentativeTrials

/-! R404: each successful fresh strip provides a distinct selected
grid circuit attached, outside the inner arm box, to the actual
crossing. The resulting Chernoff estimate concerns those selected
circuits, not merely the auxiliary tests. -/

noncomputable section

open Set MeasureTheory Filter Finset
open scoped ENNReal Classical ProbabilityTheory BigOperators

namespace KiwiLean.R404.Triangular

def outsideInner (R : ℕ) : Set Site := {x | R < 10*siteRadius x}

def exteriorOpenForArm (R : ℕ) (ω : Config) : Set Site :=
  openSites ω ∩ outsideInner R

theorem gridBox_subset_outsideInner {R t : ℕ} (hR : 0 < R) (b : GridBox R t) :
    boxAround (gridCenter t b.val) t ⊆ outsideInner R := by
  intro x hx
  have hh := (b.property x hx).1
  change R < 10*siteRadius x
  omega

theorem AnnularCandidate.select_eq_of_agrees_box {center : Site} {t : ℕ}
    {ω ω' : Config} (h : Set.EqOn ω ω' (boxAround center t)) :
    select center t ω = select center t ω' := by
  have hopen (D : AnnularCandidate center t) : D.IsOpen ω ↔ D.IsOpen ω' :=
    ⟨fun ho _ hx => (h (D.boundary_subset_box hx)).symm.trans (ho hx),
      fun ho _ hx => (h (D.boundary_subset_box hx)).trans (ho hx)⟩
  cases hsel : select center t ω with
  | none => exact ((select_none_iff.mpr fun D hD =>
      (select_none_iff.mp hsel D) ((hopen D).mpr hD))).symm
  | some C =>
    obtain ⟨hopenC,hmax⟩ := select_some_spec hsel
    exact (select_some_of_max ((hopen C).mp hopenC) (fun D hD => hmax D ((hopen D).mpr hD))).symm

theorem AnnularCandidate.measurableSet_isOpen {center : Site} {t : ℕ}
    (D : AnnularCandidate center t) : MeasurableSet {ω | D.IsOpen ω} := by
  have he : {ω | D.IsOpen ω} = ⋂ x : D.boundary, {ω : Config | ω x.val = true} := by
    ext ω
    simp only [mem_ofPred_eq,mem_iInter,AnnularCandidate.IsOpen,openSites,Set.subset_def,Subtype.forall]
  rw [he]
  exact MeasurableSet.iInter fun x =>
    (measurableSet_singleton true).preimage (measurable_pi_apply x.val)

theorem AnnularCandidate.measurableSet_select_eq_some {center : Site} {t : ℕ}
    (C : AnnularCandidate center t) : MeasurableSet {ω | select center t ω = some C} := by
  have he : {ω | select center t ω = some C} = {ω | C.IsOpen ω} ∩
      (⋃ D : {D : AnnularCandidate center t // C.score < D.score}, {ω | D.val.IsOpen ω})ᶜ := by
    ext ω
    simp only [mem_ofPred_eq,mem_inter_iff,mem_compl_iff,mem_iUnion,Subtype.exists]
    constructor
    · intro h
      obtain ⟨ho,hm⟩ := select_some_spec h
      exact ⟨ho,fun ⟨D,hD,hDo⟩ => (not_lt_of_ge (hm D hDo)) hD⟩
    · rintro ⟨ho,hn⟩
      exact select_some_of_max ho (fun D hDo => le_of_not_gt fun hD => hn ⟨D,hD,hDo⟩)
  rw [he]
  exact C.measurableSet_isOpen.inter (MeasurableSet.iUnion fun D => D.val.measurableSet_isOpen).compl

def gridAttachedFrom {R t : ℕ} (root : Site) (b : GridBox R t) : Set Config :=
  {ω | ∃ D : AnnularCandidate (gridCenter t b.val) t,
    AnnularCandidate.select (gridCenter t b.val) t ω = some D ∧
    ∃ x ∈ D.boundary, Walk (exteriorOpenForArm R ω) root x}

theorem measurableSet_gridAttachedFrom {R t : ℕ} (root : Site) (b : GridBox R t) :
    MeasurableSet (gridAttachedFrom root b) := by
  have hWalk (x : Site) : MeasurableSet {ω | Walk (exteriorOpenForArm R ω) root x} := by
    apply measurableSet_walk
    intro z
    by_cases hz : z ∈ outsideInner R
    · simpa only [exteriorOpenForArm,mem_inter_iff,hz,and_true,openSites,mem_ofPred_eq] using
        (show MeasurableSet {ω : Config | ω z = true} from
          (measurableSet_singleton true).preimage (measurable_pi_apply z))
    · simp [exteriorOpenForArm,hz]
  have h : gridAttachedFrom root b = ⋃ D : AnnularCandidate (gridCenter t b.val) t,
      {ω | AnnularCandidate.select (gridCenter t b.val) t ω = some D} ∩
        ⋃ x : D.boundary, {ω | Walk (exteriorOpenForArm R ω) root x} := by
    ext ω
    simp only [gridAttachedFrom,mem_ofPred_eq,mem_iUnion,mem_inter_iff,Subtype.exists,exists_prop]
  rw [h]
  exact MeasurableSet.iUnion fun D => D.measurableSet_select_eq_some.inter
    (MeasurableSet.iUnion fun x => hWalk x.val)

theorem gridAttachedFrom_iff_of_agrees_outer {R t : ℕ} (hR : 0 < R)
    {ω ω' : Config} (h : Set.EqOn ω ω' (outsideInner R)) (root : Site) (b : GridBox R t) :
    ω ∈ gridAttachedFrom root b ↔ ω' ∈ gridAttachedFrom root b := by
  have he : exteriorOpenForArm R ω = exteriorOpenForArm R ω' := by
    ext x
    change (ω x = true ∧ x ∈ outsideInner R) ↔ (ω' x = true ∧ x ∈ outsideInner R)
    exact ⟨fun hx => ⟨(h hx.2).symm.trans hx.1,hx.2⟩,fun hx => ⟨(h hx.2).trans hx.1,hx.2⟩⟩
  have hs := AnnularCandidate.select_eq_of_agrees_box (h.mono (gridBox_subset_outsideInner hR b))
  simp only [gridAttachedFrom,mem_ofPred_eq,he,hs]

def gridAttachmentCountFrom {R t : ℕ} [Fact (0 < t)] (root : Site) : Config → ℝ :=
  trialCount (gridAttachedFrom (R := R) (t := t) root)

theorem gridAttachmentCountFrom_eq_of_agrees_outer {R t : ℕ} [Fact (0 < t)] (hR : 0 < R)
    {ω ω' : Config} (h : Set.EqOn ω ω' (outsideInner R)) (root : Site) :
    gridAttachmentCountFrom (R := R) (t := t) root ω =
      gridAttachmentCountFrom (R := R) (t := t) root ω' := by
  unfold gridAttachmentCountFrom trialCount
  apply Finset.sum_congr rfl
  intro b _
  have he := gridAttachedFrom_iff_of_agrees_outer hR h root b
  by_cases hb : ω ∈ gridAttachedFrom root b
  · rw [indicator_of_mem hb,indicator_of_mem (he.mp hb)]
  · rw [indicator_of_notMem hb,indicator_of_notMem (he.not.mp hb)]

namespace RectangleCrossing

variable {s t : ℕ} (r : RectangleCrossing s)

theorem vertices_subset_outsideInner (hs : 0 < s) : r.vertices ⊆ outsideInner (4*s) := by
  rintro x ⟨i,rfl⟩
  have hQ : (s : ℤ) ≤ (r.path i).1 := (r.inside i).1.1
  change 4*s < 10*max (r.path i).1.natAbs (r.path i).2.natAbs
  omega

theorem attachedFrom_of_preparedTrial (ht : 0 < t) (hlarge : 480*t ≤ s)
    (C : StripColumns s t) (i : Fin C.size) {ω : Config} (hr : r.allOpen ω)
    (henv : AnnularCandidate.ExteriorEnvelope
      (gridCenter t (r.prepareStrip ht hlarge C i).grid.val) t)
    (hi : ω ∈ freshTrialEvent (r.freshMask C) (r.preparedTrials ht hlarge C) i) :
    ω ∈ gridAttachedFrom (r.path 0) (r.prepareStrip ht hlarge C i).grid := by
  let W := r.prepareStrip ht hlarge C i
  let col := stripColumn t (C.index i)
  let z := gridCenter t W.grid.val
  change _ ∈ freshAttachmentEvent r.path t col (3*(s : ℝ)) z at hi
  rw [show (readColors (r.freshMask C i) ω :
      aboveCrossing r.path t col (3*(s : ℝ)) → Bool) = fun x => ω x.val from rfl] at hi
  obtain ⟨D,hD,a,ha,x,y,hwalk,hxy,hy⟩ := hi
  have hF : freshOpenSites r.path t col (3*(s : ℝ)) (fun v => ω v.val) ⊆ exteriorOpenForArm (4*s) ω := by
    rw [freshOpenSites_read]
    intro v hv
    exact ⟨hv.1,(wideStrip_between_sides_and_outside_inner ht hlarge (C.middle i).1 (C.middle i).2
      (mem_aboveCrossing_strip hv.2)).2.2⟩
  have hR : r.vertices ⊆ exteriorOpenForArm (4*s) ω :=
    fun v hv => ⟨hr hv,r.vertices_subset_outsideInner (by omega) hv⟩
  have hwalk' : Walk (exteriorOpenForArm (4*s) ω) a (r.path 0) :=
    ((hwalk.mono hF).tail hxy (hR hy)).trans
      ((walk_between_finitePath_vertices r.path r.edge hy ⟨0,rfl⟩).mono hR)
  have hEnd : r.path 0 ∉ boxAround z t := by
    rw [boxAround_eq_prod]
    intro hb
    have hh := hb.1.1
    have he : z.1 = col := by
      change stripColumn t W.grid.val.1 = stripColumn t (C.index i)
      rw [W.grid_index]
    rw [he,r.left] at hh
    have hm := (C.middle i).1
    change 5*(s : ℤ) ≤ 4*col at hm
    omega
  have hU := hD.trans hF
  exact AnnularCandidate.selected_boundary_reachable_of_test henv
    (hU.trans inter_subset_left) hU ha hEnd hwalk'

/-- The selected-circuit count is at least the number of successes
of the prepared independent strips, since their grid boxes are
distinct and all predicted attachments survive the selector. -/
theorem trialCount_le_gridAttachmentCountFrom (ht : 0 < t) (hlarge : 480*t ≤ s)
    [Fact (0 < t)] (C : StripColumns s t) {ω : Config} (hr : r.allOpen ω)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t) :
    trialCount (freshTrialEvent (r.freshMask C) (r.preparedTrials ht hlarge C)) ω ≤
      gridAttachmentCountFrom (R := 4*s) (t := t) (r.path 0) ω := by
  let b (i : Fin C.size) := (r.prepareStrip ht hlarge C i).grid
  let E := freshTrialEvent (r.freshMask C) (r.preparedTrials ht hlarge C)
  let G := gridAttachedFrom (R := 4*s) (t := t) (r.path 0)
  have hB : Function.Injective b := r.prepareStrip_grid_injective ht hlarge C
  have he (i) : E i ⊆ G (b i) ∪ {ω' | ¬ r.allOpen ω'} := by
    intro ω' h
    by_cases ho : r.allOpen ω'
    · exact Or.inl (r.attachedFrom_of_preparedTrial ht hlarge C i ho (henv (b i)) h)
    · exact Or.inr ho
  change (∑ i, (E i).indicator (fun _ => (1 : ℝ)) ω) ≤
    ∑ y, (G y).indicator (fun _ => (1 : ℝ)) ω
  calc
    _ ≤ ∑ i, (G (b i)).indicator (fun _ => (1 : ℝ)) ω := by
      apply Finset.sum_le_sum
      intro i _
      by_cases hw : ω ∈ E i
      · have hh : ω ∈ G (b i) := (he i hw).resolve_right (fun h => h hr)
        simp only [indicator_of_mem hw,indicator_of_mem hh,le_rfl]
      · rw [indicator_of_notMem hw]
        exact indicator_nonneg (fun _ _ => zero_le_one) ω
    _ = ∑ y ∈ Finset.univ.image b, (G y).indicator (fun _ => (1 : ℝ)) ω := by
      rw [Finset.sum_image (fun _ _ _ _ h => hB h)]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _)
      (fun _ _ _ => indicator_nonneg (fun _ _ => zero_le_one) ω)


/-- The three local finite-rectangle/circuit RSW lower bounds, at the
actual geometrically prepared boxes and widths. No Bernoulli
independence or chosen-circuit attachment is part of these inputs. -/
structure PreparedRSW (ht : 0 < t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (p : Set.Icc (0 : ℝ) 1) (c₁ c₂ c₃ : ℝ) : Prop where
  small : ∀ i, c₁ ≤ (colorsOnLaw (r.preparedTrialDomain ht hlarge C i) p).real
    (smallCircuitTrial (r.preparedTrialDomain ht hlarge C i)
      (gridCenter t (r.prepareStrip ht hlarge C i).grid.val) t)
  large : ∀ i, c₂ ≤ (colorsOnLaw (r.preparedTrialDomain ht hlarge C i) p).real
    (largeCircuitTrial (r.preparedTrialDomain ht hlarge C i)
      (r.prepareStrip ht hlarge C i).peak t)
  bridge : ∀ i, c₃ ≤ (colorsOnLaw (r.preparedTrialDomain ht hlarge C i) p).real
    (bridgeWalkTrial (r.preparedTrialDomain ht hlarge C i)
      (r.prepareStrip ht hlarge C i).peak (gridCenter t (r.prepareStrip ht hlarge C i).grid.val) t)

/-- Weighted exponential estimate for failure to attach the actual
selected circuits to a fixed representative. Counted paths use only
sites strictly outside the independent inner arm box. -/
theorem weighted_representative_attachment_failure [Fact (0 < t)]
    (ht : 20 ≤ t) (hlarge : 480*t ≤ s) (C : StripColumns s t)
    (p : Set.Icc (0 : ℝ) 1) {c₁ c₂ c₃ : ℝ} (h₁ : 0 ≤ c₁) (h₂ : 0 ≤ c₂) (h₃ : 0 ≤ c₃)
    (henv : ∀ b : GridBox (4*s) t, AnnularCandidate.ExteriorEnvelope (gridCenter t b.val) t)
    (hRSW : r.PreparedRSW Fact.out hlarge C p c₁ c₂ c₃) :
    (siteLaw p).real (r.representativeEvent ∩
      {ω | gridAttachmentCountFrom (R := 4*s) (t := t) (r.path 0) ω ≤ (c₁*c₂*c₃/2)*(C.size : ℝ)}) ≤
      (siteLaw p).real r.representativeEvent *
        Real.exp (-(attachmentRate*(c₁*c₂*c₃)*(C.size : ℝ))) := by
  refine (measureReal_mono (s₂ := r.representativeEvent ∩
    {ω | trialCount (freshTrialEvent (r.freshMask C) (r.preparedTrials Fact.out hlarge C)) ω ≤
      (c₁*c₂*c₃/2)*(C.size : ℝ)}) ?_).trans ?_
  · rintro ω ⟨hrep,hbad⟩
    exact ⟨hrep,(r.trialCount_le_gridAttachmentCountFrom Fact.out hlarge C hrep.1 henv).trans hbad⟩
  · exact r.weighted_representative_trial_failure ht hlarge C p h₁ h₂ h₃ hRSW.small hRSW.large hRSW.bridge

end RectangleCrossing

theorem measurable_gridAttachmentCountFrom {R t : ℕ} [Fact (0 < t)] (root : Site) :
    Measurable (gridAttachmentCountFrom (R := R) (t := t) root) :=
  measurable_trialCount (measurableSet_gridAttachedFrom root)


#print axioms measurableSet_gridAttachedFrom
#print axioms gridAttachedFrom_iff_of_agrees_outer
#print axioms RectangleCrossing.attachedFrom_of_preparedTrial
#print axioms RectangleCrossing.trialCount_le_gridAttachmentCountFrom
#print axioms RectangleCrossing.weighted_representative_attachment_failure

end KiwiLean.R404.Triangular
