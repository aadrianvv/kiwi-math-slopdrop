import KiwiLean.R404.TriangularShortcutQuadTopology
import KiwiLean.R404.ShortcutGoodRadii

/-! R404 SHORTCUTS §5: actual measurable limit disk and annulus
observables. Compact ends allow a countable joint-radius test, so
the monotone/Fubini good-radii argument applies to the actual law. -/

noncomputable section

open Set Filter Function Metric MeasureTheory
open scoped ENNReal Topology

namespace KiwiLean.R404.Triangular

def shortcutClosedExterior (z : PhysicalPlane) (b : ℝ) : Set PhysicalPlane :=
  {u | b ≤ dist u z}

def shortcutOpenExterior (z : PhysicalPlane) (b : ℝ) : Set PhysicalPlane :=
  {u | b < dist u z}

theorem isClosed_shortcutClosedExterior (z : PhysicalPlane) (b : ℝ) :
    IsClosed (shortcutClosedExterior z b) := isClosed_le continuous_const (continuous_id.dist continuous_const)

theorem isOpen_shortcutOpenExterior (z : PhysicalPlane) (b : ℝ) :
    IsOpen (shortcutOpenExterior z b) := isOpen_lt continuous_const (continuous_id.dist continuous_const)

theorem interior_shortcutClosedExterior (z : PhysicalPlane) {b : ℝ} (hb : 0 < b) :
    interior (shortcutClosedExterior z b) = shortcutOpenExterior z b := by
  have H : shortcutClosedExterior z b = (ball z b)ᶜ := by
    ext x
    change b ≤ dist x z ↔ ¬dist x z < b
    exact not_lt.symm
  rw [H,interior_compl,closure_ball z hb.ne']
  ext x
  change (¬dist x z ≤ b) ↔ b < dist x z
  exact not_le

theorem ShortcutQuadTopology.hits_mono {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) {U V U' V' : Set PhysicalPlane}
    (hU : U ⊆ U') (hV : V ⊆ V') {k : State} (h : D.hits U V k) :
    D.hits U' V' k := by
  obtain ⟨Q,hQ,hQU,hQV⟩ := h
  exact ⟨Q,hQ,hQU.trans hU,hQV.trans hV⟩

def ShortcutQuadTopology.limitPair {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (z w : PhysicalPlane) (r : ℝ) : Set State :=
  {k | D.hits (ball z r) (ball w r) k}

def ShortcutQuadTopology.limitAnnulus {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (z : PhysicalPlane) (r b : ℝ) : Set State :=
  {k | D.hits (ball z r) (shortcutOpenExterior z b) k}

theorem ShortcutQuadTopology.isOpen_limitPair {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (z w : PhysicalPlane) (r : ℝ) :
    IsOpen (D.limitPair z w r) := D.openHits _ _ isOpen_ball isOpen_ball

theorem ShortcutQuadTopology.isOpen_limitAnnulus {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (z : PhysicalPlane) (r b : ℝ) :
    IsOpen (D.limitAnnulus z r b) := D.openHits _ _ isOpen_ball (isOpen_shortcutOpenExterior _ _)

private theorem firstSide_nonempty (Q : ShortcutQuad PhysicalPlane) :
    Q.firstSide.Nonempty := by
  refine ⟨Q.chart.symm (Q.left,0),?_⟩
  change (Q.chart (Q.chart.symm _)).1 = Q.left ∧ |(Q.chart (Q.chart.symm _)).2| ≤ Q.halfWidth
  rw [Q.chart.apply_symm_apply]
  exact ⟨rfl,by simpa only [abs_zero] using Q.width_pos.le⟩

private theorem lastSide_nonempty (Q : ShortcutQuad PhysicalPlane) :
    Q.lastSide.Nonempty := by
  refine ⟨Q.chart.symm (Q.right,0),?_⟩
  change (Q.chart (Q.chart.symm _)).1 = Q.right ∧ |(Q.chart (Q.chart.symm _)).2| ≤ Q.halfWidth
  rw [Q.chart.apply_symm_apply]
  exact ⟨rfl,by simpa only [abs_zero] using Q.width_pos.le⟩

theorem ShortcutQuadTopology.mem_limitAnnulus_iff_rat {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (z : PhysicalPlane) (r b : ℝ) (k : State) :
    k ∈ D.limitAnnulus z r b ↔
      ∃ (r' b' : ℚ), (r':ℝ) < r ∧ b < (b':ℝ) ∧ k ∈ D.limitAnnulus z r' b' := by
  constructor
  · rintro ⟨Q,hQ,hA,hB⟩
    have hc : Continuous (fun x : PhysicalPlane => dist x z) := continuous_id.dist continuous_const
    obtain ⟨a,ha,haMax⟩ := Q.isCompact_firstSide.exists_isMaxOn (firstSide_nonempty Q) hc.continuousOn
    obtain ⟨c,hc',hcMin⟩ := Q.isCompact_lastSide.exists_isMinOn (lastSide_nonempty Q) hc.continuousOn
    obtain ⟨r',hr₁,hr₂⟩ := exists_rat_btwn (show dist a z < r from hA ha)
    obtain ⟨b',hb₁,hb₂⟩ := exists_rat_btwn (show b < dist c z from hB hc')
    exact ⟨r',b',hr₂,hb₁,Q,hQ,fun x hx => (haMax hx).trans_lt hr₁,fun x hx => hb₂.trans_le (hcMin hx)⟩
  · rintro ⟨r',b',hr,hb,hh⟩
    exact D.hits_mono (ball_subset_ball hr.le) (fun u hu => hb.trans (show (b':ℝ) < dist u z from hu)) hh

theorem ShortcutQuadTopology.measurableSet_limitAnnulus_joint {State : Type*}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D : ShortcutQuadTopology State) (z : PhysicalPlane) :
    MeasurableSet {p : (ℝ × ℝ) × State | p.2 ∈ D.limitAnnulus z p.1.1 p.1.2} := by
  have H : {p : (ℝ × ℝ) × State | p.2 ∈ D.limitAnnulus z p.1.1 p.1.2} =
      ⋃ a : ℚ, ⋃ b : ℚ, ((Ioi (a:ℝ) ×ˢ Iio (b:ℝ)) ×ˢ D.limitAnnulus z a b) := by
    ext p
    rw [mem_ofPred_eq,D.mem_limitAnnulus_iff_rat]
    simp only [mem_iUnion,mem_prod,mem_Ioi,mem_Iio]
    exact ⟨fun ⟨a,b,ha,hb,h⟩ => ⟨a,b,⟨ha,hb⟩,h⟩, fun ⟨a,b,⟨ha,hb⟩,h⟩ => ⟨a,b,ha,hb,h⟩⟩
  rw [H]
  exact MeasurableSet.iUnion (fun a => MeasurableSet.iUnion (fun b =>
    (measurableSet_Ioi.prod measurableSet_Iio).prod (D.isOpen_limitAnnulus z a b).measurableSet))

theorem ShortcutQuadTopology.measurable_limitAnnulus_probability {State : Type*}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D : ShortcutQuadTopology State) (z : PhysicalPlane) (ν : Measure State) [IsFiniteMeasure ν] :
    Measurable (fun p : ℝ × ℝ => ν.real (D.limitAnnulus z p.1 p.2)) :=
  (measurable_measure_prodMk_left (D.measurableSet_limitAnnulus_joint z)).ennreal_toReal

theorem ShortcutQuadTopology.limitAnnulus_mono {State : Type*} [TopologicalSpace State]
    (D : ShortcutQuadTopology State) (z : PhysicalPlane) {r r' b b' : ℝ} (hr : r ≤ r') (hb : b' ≤ b) :
    D.limitAnnulus z r b ⊆ D.limitAnnulus z r' b' :=
  fun _ h => D.hits_mono (ball_subset_ball hr) (fun u hu => hb.trans_lt (show b < dist u z from hu)) h

theorem ShortcutQuadTopology.ae_good_annulus_radii {State : Type*}
    [TopologicalSpace State] [MeasurableSpace State] [OpensMeasurableSpace State]
    (D : ShortcutQuadTopology State) (z : PhysicalPlane) (ν : Measure State) [IsFiniteMeasure ν] :
    ∀ᵐ b ∂(volume : Measure ℝ), ∀ᵐ r ∂(volume : Measure ℝ),
      ShortcutDiagonalGood (fun p => ν.real (D.limitAnnulus z p.1 p.2)) r b :=
  ae_ae_shortcutDiagonalGood (D.measurable_limitAnnulus_probability z ν)
    (fun c _ _ h => measureReal_mono (D.limitAnnulus_mono z h (sub_le_sub_left h c)))

theorem ShortcutQuadTopology.ae_good_pair_radii {State : Type*}
    [TopologicalSpace State] [MeasurableSpace State]
    (D : ShortcutQuadTopology State) (z w : PhysicalPlane) (ν : Measure State) [IsFiniteMeasure ν] :
    ∀ᵐ r ∂(volume : Measure ℝ), ShortcutRightGood (fun a => ν.real (D.limitPair z w a)) r :=
  ae_shortcutRightGood (fun _ _ h => measureReal_mono (fun _ hP =>
    D.hits_mono (ball_subset_ball h) (ball_subset_ball h) hP))

#print axioms ShortcutQuadTopology.ae_good_annulus_radii
#print axioms ShortcutQuadTopology.ae_good_pair_radii

end KiwiLean.R404.Triangular
