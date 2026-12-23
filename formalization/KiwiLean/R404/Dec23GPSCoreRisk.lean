import KiwiLean.R404.Dec23GPSLocalActivation
import KiwiLean.R404.Dec23GPSLocalSignedWindow
import KiwiLean.R404.Dec23GPSPhysicalPivotExtraction

/-! A true GPS §8 discrete stability inequality. The factor q_T is exact;
the expectation involves only the other activation bits and an explicitly
described finite four-flank event, not a path law or an unspecified
instability oracle. The event on the left quantifies over the full real
interval [-T,T] of the original near-critical process. -/
noncomputable section
open Real Set Filter Metric MeasureTheory ProbabilityTheory
open scoped ENNReal BigOperators Topology Classical
namespace KiwiLean.R404.Triangular.GPSPlane
open GPSMarks GPSQuad GPSCutoff GPSLocal

def coreRisk (i : Site) (t : ℕ) (keep : Config → Set Site) : Set (Config × Config) :=
  {p | i∉keep p.1 ∧ switchedCore i t p.1 p.2}
theorem meas_coreRisk (i : Site) (t : ℕ) {keep : Config → Set Site} (meas : ∀j,MeasurableSet {w | j∈keep w}) :
    MeasurableSet (coreRisk i t keep) := (measurable_fst (meas i).compl).inter (measurable_switched i t)

private theorem prod_real_test (μ ν : Measure Config) [IsProbabilityMeasure μ] [IsProbabilityMeasure ν]
    (S : Set (Config × Config)) (mS : MeasurableSet S) :
    (μ.prod ν).real S = ∫ w, ν.real (Prod.mk w ⁻¹' S) ∂μ := by
  rw [measureReal_def,Measure.prod_apply mS]
  exact (integral_toReal (measurable_measure_prodMk_left mS).aemeasurable
    (Eventually.of_forall fun _ => measure_lt_top _ _)).symm

private theorem measurable_own_active (i : Site) : MeasurableSet {p : Config × Config | p.2 i=true} := by
  change MeasurableSet ((fun p : Config × Config => p.2 i) ⁻¹' ({true} : Set Bool))
  exact ((measurable_pi_apply i).comp measurable_snd) (measurableSet_singleton true)

theorem single_core_cost (i : Site) (t : ℕ) {keep : Config → Set Site} (meas : ∀j,MeasurableSet {w | j∈keep w})
    (q : Bias) :
    ((siteLaw half).prod (siteLaw q)).real ({p : Config × Config | p.2 i=true} ∩ coreRisk i t keep) =
    q.val*((siteLaw half).prod (siteLaw q)).real (coreRisk i t keep) := by
  have E := meas_coreRisk i t meas
  have A := measurable_own_active i
  rw [prod_real_test _ _ _ (A.inter E),prod_real_test _ _ _ E,← integral_const_mul]
  apply integral_congr_ae (Eventually.of_forall (fun w => ?_))
  apply own_bit_factor i q _ (measurable_prodMk_left E)
  intro x y same
  exact and_congr_right (fun _ => switched_local (fun _ _ => rfl) (fun j _ ne => same j ne))

def windowAlarm (R r T rate : ℝ) (hr : 0≤rate) (Q : Quad Plane) (keep : Config → Set Site) : Set Marks :=
  {m | ∃ s ∈ Icc (-T) T,
    let a := process rate hr m s
    let b := signedCut rate hr keep m s
    (crossed (region R a) Q ∧ ¬almostCrossed (region R b) r Q) ∨
    (crossed (region R b) Q ∧ ¬almostCrossed (region R a) r Q)}

theorem protected_cutoff_cost {R r T rate : ℝ} (rp : 0<R) (pos : 0<r) (hr : 0≤rate) (hT : 0≤T)
    (Q : Quad Plane) (sep : Disjoint (thickening r (side Q false)) (thickening r (side Q true)))
    {t : ℕ} (pt : 2≤t) (fine : (4/3 + 2*((t+1:ℕ):ℝ))/R < r/2)
    (keep : Config → Set Site) (meas : ∀i,MeasurableSet {w | i∈keep w}) :
    let q := activatedBias rate T hr hT
    markLaw.real (windowAlarm R r T rate hr Q keep) ≤
      q.val*∑ i : around rp Q, ((siteLaw half).prod (siteLaw q)).real (coreRisk i t keep) := by
  let q := activatedBias rate T hr hT
  let J (i : around rp Q) := {p : Config × Config | p.2 i=true} ∩ coreRisk i t keep
  have mJ (i : around rp Q) : MeasurableSet (J i) := (measurable_own_active i.val).inter (meas_coreRisk i t meas)
  have covers : windowAlarm R r T rate hr Q keep ⊆ markFrame q ⁻¹' ⋃ i, J i := by
    rintro m ⟨s,hs,alarm⟩
    let P := markFrame q m
    let a := process rate hr m s
    let b := signedCut rate hr keep m s
    obtain ⟨aa,bb,agree⟩ := signed_window_allowed hr hT keep m hs
    have H (x y : Config) (ax : allowed P.1 P.2 x) (ay : allowed P.1 P.2 y) (eq : EqOn x y (keep P.1))
        (c : crossed (region R x) Q ∧ ¬almostCrossed (region R y) r Q) : P∈⋃i, J i := by
      obtain ⟨i,ii,ne,w,mix,arms⟩ := true_guarded_four rp pos Q sep pt fine x y c.1 c.2
      have act : P.2 i=true := by
        by_cases e : x i=P.1 i
        · exact ay i (fun j => ne (e.trans j.symm))
        · exact ax i e
      refine mem_iUnion.mpr ⟨⟨i,ii⟩,act,fun ki => ne (eq ki),w,fun j _ nd => ?_,arms⟩
      rcases mix j with e|e
      · exact ax j (fun v => nd (e.trans v))
      · exact ay j (fun v => nd (e.trans v))
    exact alarm.elim (H a b aa bb agree) (H b a bb aa agree.symm)
  refine (measureReal_mono (μ:=markLaw) covers).trans ?_
  rw [← map_measureReal_apply (frame_preserving q).measurable (MeasurableSet.iUnion mJ),(frame_preserving q).map_eq]
  refine (measureReal_iUnion_fintype_le J).trans_eq ?_
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun i _ => single_core_cost i.val t meas q

#print axioms protected_cutoff_cost
end KiwiLean.R404.Triangular.GPSPlane
