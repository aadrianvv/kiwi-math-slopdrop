import KiwiLean.R404.RingRoughRailGap

/-! An active but overlapping child has a true limiting bit on every
coupling. Its probability error is bounded on the original critical
field, irrespective of all other queried events. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {A : Banks} {w : Seam.Window} {p q : Tile}

theorem passage_measurable (A : Banks) (w : Seam.Window) (p q : Tile) (b : Bool) (n : ℕ) :
    MeasurableSet (passage A w p q b n) := by
  simp only [passage,sameColour_sites]
  apply path_measurable
  intro x
  by_cases h : x ∈ slab A w n
  · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and]
    exact (measurableSet_singleton b).preimage (measurable_pi_apply _)
  simp [h]

theorem Shared.cauchy (h : Shared A w p q)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical)) (b : Bool) :
    eventCauchy μ (fun n => G n ⁻¹' passage A w p q b n) := by
  apply eventCauchy_of_read_limit μ _ univ
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have sm := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const ep
  obtain ⟨M,ok⟩ := eventually_atTop.mp sm
  filter_upwards [h M] with n Hn
  obtain ⟨F,big,sub⟩ := Hn
  have eq : errors (G n ⁻¹' passage A w p q b n) univ = G n ⁻¹' (passage A w p q b n)ᶜ := by
    ext; simp [errors]
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg,eq,
    (law n).measureReal_preimage (passage_measurable ..).compl.nullMeasurableSet]
  simp only [passage,sameColour_sites]
  exact (overlapping_banks (p:=critical) rfl (slab A w n)
    (p n).sites (q n).sites b F fun x hx =>
      ⟨(sub x hx).1.1,(sub x hx).1.2,(sub x hx).2⟩).trans_lt (ok _ big)

theorem Plan.remote_children (D : Plan A w p q)
    (charts : DomainCharts) (a : RatedSet A) (b : Rated p) (c : Rated q) (far : Remote p q)
    {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω} [IsFiniteMeasure μ]
    {G : ℕ → Ω → Config} (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical)) (col : Bool)
    (work : ∀ᶠ m in atTop, D.Geometry m → ∀ j, D.passes m j →
      Remote (D.source m j) (D.sink m j) → eventCauchy μ (fun n =>
        G n ⁻¹' passage A (D.child m j) (D.source m j) (D.sink m j) col n)) :
    eventCauchy μ (fun n => G n ⁻¹' passage A w p q col n) := by
  apply D.combine charts a b c far law col
  filter_upwards [D.geometry a b c far,work] with m size good j hit
  rcases D.gaps size (kit_rated a w b c) far j hit with gap|overlap
  · exact good size j hit gap
  exact overlap.cauchy law col

#print axioms Plan.remote_children
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
