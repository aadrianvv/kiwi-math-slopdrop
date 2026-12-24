import KiwiLean.R404.CutoffRisk
import KiwiLean.R404.CutoffBias

/-! # It suffices to converge with a fixed arm cutoff

At time −1 retain the new site colours only at sites having
four alternating arms in the initial critical configuration.
The estimates also work for any measurable enlargement of this
set. No compatibility of the fixed-cutoff limits is required. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set Filter MeasureTheory GPSMarks GPSLocal GPSCutoff
open scoped ENNReal Topology Classical

abbrev Rule := ℝ → ℝ → Config → Set Site
def selected (e R : ℝ) := importantSites (microRadius e R)
def localRule (keep : Rule) : Prop :=
  ∀ e R i, MeasurableSet {w | i ∈ keep e R w}
def covers (keep : Rule) : Prop :=
  ∀ e > 0, ∀ᶠ R in atTop, ∀ i w, physicalArms i (microRadius e R) w → i ∈ keep e R w

def state (keep : Rule) (e : ℝ) (i : ℕ) (m : Marks) :=
  encode (meshRadius i) (mesh_pos i)
    (signedCut (rate (meshRadius i)) (rate_nonneg _) (keep e (meshRadius i)) m (-1))

def law (keep : Rule) (e : ℝ) (i : ℕ) : Law :=
  ProbabilityMeasure.map (⟨markLaw,inferInstance⟩ : ProbabilityMeasure Marks) (state keep e i)

theorem measurable_state {keep : Rule} (meas : localRule keep) (e : ℝ) (i : ℕ) :
    Measurable (state keep e i) := by
  apply (continuous_encode (meshRadius i) (mesh_pos i)).measurable.comp
  apply Measurable.of_eval
  intro z
  exact Measurable.ite (physical_split_field.measurable.fst (meas _ _ _))
    ((measurable_pi_apply z).comp (measurePreserving_configuration _).measurable)
    ((measurable_pi_apply z).comp physical_split_field.measurable.fst)

theorem comparison {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {keep : Rule} (meas : localRule keep) (sub : covers keep) {δ : ℝ} (pos : 0 < δ) :
    ∀ᶠ e in 𝓝[>] (0:ℝ), ∀ᶠ i in atTop,
      CoupledWithin (nearState (-1) i) (law keep e i) δ := by
  have bound := signed_window_of_order dp order testFamily testFamily_dense pos
    zero_le_one (by norm_num : (0:ℝ) ≤ 4) rate_nonneg (fine_rate.mono fun _ h => h.1)
    keep meas sub δ pos
  filter_upwards [bound] with e good
  filter_upwards [mesh_big.eventually good,mesh_big.eventually fine_rate] with i hi eq
  let R := meshRadius i
  let p := biasAt (rate R) (rate_nonneg _) (-1)
  let a := fun m => encode R (mesh_pos i) (configuration p m)
  let pair := fun m => (a m,state keep e i m)
  have ma : Measurable a := (continuous_encode _ _).measurable.comp
    (measurePreserving_configuration _).measurable
  have mp : Measurable pair := ma.prodMk (measurable_state meas e i)
  let marks : ProbabilityMeasure Marks := ⟨markLaw,inferInstance⟩
  refine ⟨marks.map pair,⟨measurable_fst,?_⟩,⟨measurable_snd,?_⟩,?_⟩
  · change (markLaw.map pair).map Prod.fst =
      (siteLaw (nearCriticalProbability (-1) R)).map (encode R (mesh_pos i))
    rw [Measure.map_map measurable_fst mp,← eq.2,← (measurePreserving_configuration _).map_eq,
      Measure.map_map (continuous_encode _ _).measurable (measurePreserving_configuration _).measurable]
    rfl
  · change (markLaw.map pair).map Prod.snd = markLaw.map _
    rw [Measure.map_map measurable_snd mp]
    rfl
  change markLaw.map pair _ ≤ _
  rw [Measure.map_apply mp (isOpen_lt continuous_const continuous_dist).measurableSet]
  apply (ENNReal.toReal_le_toReal (measure_ne_top _ _) ENNReal.ofReal_ne_top).mp
  rw [ENNReal.toReal_ofReal pos.le]
  apply le_trans _ (hi (mesh_pos i))
  apply measureReal_mono (μ:=markLaw)
  intro m h
  exact ⟨-1,⟨le_rfl,by norm_num⟩,(show δ < dist (pair m).1 (pair m).2 from h).le⟩

theorem snapshot {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {keep : Rule} (meas : localRule keep) (sub : covers keep)
    (fixed : ∃ᶠ e in 𝓝[>] (0:ℝ), ∃ v, Tendsto (law keep e) atTop (𝓝 v)) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  apply exists_weak_limit_of_coupled_cutoffs
  intro δ pos
  obtain ⟨e,⟨v,hv⟩,close⟩ := (fixed.and_eventually (comparison dp order meas sub pos)).exists
  exact ⟨law keep e,v,hv,close⟩

theorem selected_meas : localRule selected := fun _ _ i => important_meas i _
theorem selected_covers : covers selected := fun _ _ => Eventually.of_forall fun _ _ _ h => h

#print axioms comparison
#print axioms snapshot
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
