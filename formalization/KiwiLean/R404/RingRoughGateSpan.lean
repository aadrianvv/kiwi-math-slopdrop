import KiwiLean.R404.RingRoughGateMatrix

/-! Uniform approximation of a painted spanning-component count by
a mesh-independent formula on ordinary paths. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom
open scoped Topology Classical

def gateSignal {k : ℕ} (e γ δ a : ℝ) (y : Tuple k) (σ : Fin k → Bool)
    (j : Fin k) (m : ℕ) (idx : GateIndex (32*m)) (n : ℕ) :=
  {ω | gateQuery (32*m) (gateWidth a m n) ⌊δ*meshRadius n⌋₊ (microRadius e (meshRadius n))
    (shiftConfig (points γ n y j) (tuplePaint γ δ y σ n ω)) idx}

theorem span_of_gates {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (charts : DomainCharts) (G : ℕ → Ω → Config)
    (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {k : ℕ} {e γ δ a : ℝ} {y : Tuple k} {σ : Fin k → Bool} {j : Fin k}
    (gp : 0 < γ) (ap : 0 < a) (ae : 3*a ≤ e) (small : δ ≤ a/2) (dp : 0 < δ)
    (dist : Pairwise fun i j => 7*a < γ*dist (y i) (y j))
    (tests : ∀ᶠ m in atTop, ∀ idx, eventCauchy μ (fun n => G n ⁻¹' gateSignal e γ δ a y σ j m idx n)) :
    eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n) := by
  apply eventCauchy_approx
  intro ε ep
  obtain ⟨m,⟨pay,big⟩,good⟩ := (((sparse_rows charts ep).and (eventually_ge_atTop 4)).and tests).exists
  let r := gateWidth a m
  let s := fun n => ⌊δ*meshRadius n⌋₊
  let t := fun n => microRadius e (meshRadius n)
  let u := fun n ω => shiftConfig (points γ n y j) (tuplePaint γ δ y σ n (G n ω))
  refine ⟨fun n => {ω | matrix (32*m) (r n) (s n) (t n) (u n ω)},
    matrix_cauchy μ (l:=32*m) (r:=r) (s:=s) (t:=t) (u:=u) good,?_⟩
  filter_upwards [gate_scales ap ae small dp big,separated_disks gp ap dist] with n scale sep
  obtain ⟨scale,inner⟩ := scale
  let F := shiftConfig (points γ n y j) ∘ G n
  have pres : MeasurePreserving F μ (siteLaw critical) :=
    (measurePreserving_shiftConfig critical _).comp (law n)
  refine (measureReal_mono (s₂:=F ⁻¹' badRow (32*m) (r n) (m*r n)) ?_).trans ?_
  · intro ω mismatch
    by_contra clear
    have eq := read scale (row_good clear (row_unpainted scale inner sep j σ (G n ω)))
    rcases mismatch with ⟨p,q⟩ | ⟨p,q⟩
    · exact q (eq.mp p)
    exact q (eq.mpr p)
  rw [pres.measureReal_preimage (bad_row_measurable ..).nullMeasurableSet]
  exact pay _ scale.pos

#print axioms span_of_gates
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Corridor
