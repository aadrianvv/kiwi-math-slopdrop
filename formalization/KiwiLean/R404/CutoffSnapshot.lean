import KiwiLean.R404.CutoffFrames

/-! # Reduction to measurements of the unmarked critical field

At each of the two truncations it suffices to find arbitrarily
small usable scales. The displayed condition contains only
critical integrals over finitely many separated sites. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot
open scoped ENNReal NNReal Topology Classical

def CriticalTests (e : ℝ) : Prop :=
  ∀ (S : Finset Index) (t u : ℚ), 0 < t → t < u → u < 1 →
    ∃ᶠ η in 𝓝[>] (0:ℝ),
      limsup (statistic e η S t) atTop ≤ liminf (statistic e η S u) atTop

theorem fixed_limit {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    {e : ℝ} (ep : 0 < e) (input : CriticalTests e) :
    ∃ v, Tendsto (law selected e) atTop (𝓝 v) := by
  apply weak_of_tests
  intro S t u tp tu u1
  change limsup (actual e S t) atTop ≤ liminf (actual e S u) atTop
  obtain ⟨C,cp,count⟩ := touch_count S t
  apply ENNReal.le_of_forall_pos_le_add
  intro ε pos fin
  let δ : ℝ≥0∞ := (ε:ℝ≥0∞)/2
  have dp' : 0 < δ := ENNReal.half_pos (by positivity)
  have dn : δ ≠ ∞ := by unfold δ;finiteness
  obtain ⟨η,cmp,small⟩ := ((input S t u tp tu u1).and_eventually
    (close_rare dp order ep cp (ENNReal.toReal_pos dp'.ne' dn))).exists
  have upper : limsup (statistic e η S t) atTop < liminf (actual e S u) atTop + δ :=
    (cmp.trans (liminf_le_liminf (Eventually.of_forall fun i =>
      (sandwich e η S u i).1))).trans_lt (ENNReal.lt_add_right fin.ne dp'.ne')
  refine limsup_le_of_le (h:=?_)
  filter_upwards [mesh_big.eventually small,eventually_lt_of_limsup_lt upper] with i cost bound
  have price := cost (touch S t i) (count i)
  have le : markLaw (badPair (touch S t i) (meshRadius i) e η) ≤ δ :=
    (ENNReal.toReal_le_toReal (measure_ne_top _ _) dn).mp price
  refine (sandwich e η S t i).2.trans ((add_le_add bound.le le).trans_eq ?_)
  rw [add_assoc,show δ+δ=ε by exact ENNReal.add_halves _]

theorem snapshot_of_critical {d : ℝ} (dp : 0 < d)
    (order : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (input : ∃ᶠ e in 𝓝[>] (0:ℝ), CriticalTests e) :
    ∃ v, Tendsto (nearState (-1)) atTop (𝓝 v) := by
  exact snapshot dp order selected_meas selected_covers
    ((input.and_eventually self_mem_nhdsWithin).mono fun _ h => fixed_limit dp order h.2 h.1)

#print axioms snapshot_of_critical
end KiwiLean.R404.Triangular.GPSPlane.Cutoff
