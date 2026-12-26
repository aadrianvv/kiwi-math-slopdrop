import KiwiLean.R404.RingRoughWallPortal

/-! A growing common portion of the original terminal unions makes
the entire probe deterministic. It is then unnecessary to price the
individual pairs arising from clipping to separate domain pieces. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {H : Probe}

def Abundant (U : Set Site) (M : ℕ) :=
  ∃ F : Finset Site, M ≤ F.card ∧ ∀ x ∈ F, x ∈ U

def Common (H : Probe) := ∀ M : ℕ, ∀ᶠ n in atTop,
  Abundant (sites H.D n ∩ sites H.P n ∩ sites H.Q n) M

theorem Probe.core (H : Probe) (n : ℕ) :
    MeasurableSet {ω : Config | across (sites H.D n ∩ {x | ω x = H.b})
      (sites H.P n) (sites H.Q n)} := by
  apply path_measurable
  intro x
  by_cases h : x ∈ sites H.D n
  · simp only [mem_ofPred_eq,mem_inter_iff,h,true_and]
    exact (measurableSet_singleton H.b).preimage (measurable_pi_apply _)
  simp [h]

theorem Common.miss (h : Common H) : Vanishes (fun n => (H.read n)ᶜ) := by
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  have sm := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).eventually_lt_const ep
  obtain ⟨M,ok⟩ := eventually_atTop.mp sm
  filter_upwards [h M] with n Hn
  obtain ⟨F,big,sub⟩ := Hn
  rw [Real.dist_eq,sub_zero,abs_of_nonneg measureReal_nonneg]
  have eq := (measurePreserving_shiftConfig critical (H.z n)).measureReal_preimage
    (H.core n).compl.nullMeasurableSet
  exact eq.trans_lt ((overlapping_banks (p:=critical) rfl (sites H.D n)
    (sites H.P n) (sites H.Q n) H.b F fun x hx =>
      ⟨(sub x hx).1.1,(sub x hx).1.2,(sub x hx).2⟩).trans_lt (ok _ big))

theorem Common.adjoin {S : Set Signal} (h : Common H) : Adjoin S H.read := by
  have ms (n) : MeasurableSet (H.read n) := (H.core n).preimage
    (measurePreserving_shiftConfig critical _).measurable
  simpa only [compl_compl] using (h.miss.adjoin (S:=S) (fun n => (ms n).compl)).neg

def needed (A : Set Probe) := selected {H ∈ A | ¬Common H}

theorem needed_angular {M : PortalCutoff}
    (prices : PositivePrices (needed (portals (fun _ => 0) M ∪ panels))) :
    IntegerPathPrices := by
  let A := portals (fun _ => 0) M ∪ panels
  have add (H : Probe) (h : H ∈ A) : Adjoin (needed A) H.read := by
    by_cases heavy : Common H
    · exact heavy.adjoin
    exact adjoin_selected ⟨h,heavy⟩
  refine ⟨M,transfer prices ?_⟩
  rintro E (he|he)
  · obtain ⟨H,hH,rfl⟩ := read_portals _ _ he
    exact add H (.inl hH)
  obtain ⟨H,hH,rfl⟩ := read_panels he
  exact add H (.inr hH)

#print axioms Common.adjoin
#print axioms needed_angular
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
