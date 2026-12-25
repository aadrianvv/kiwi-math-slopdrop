import KiwiLean.R404.RingRoughPaintedCount

/-! Conditional component convergence from the separate indicators.
A single coupling is used, but the limit of any individual indicator
and the entire joint law can remain unnamed. -/

noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom Seam.Arms
open scoped Topology Classical

theorem tuple_ring_measurable {k : ℕ} (γ ρ η : ℝ) (y : Tuple k) (n : ℕ) :
    MeasurableSet (tupleRings γ ρ η y n) := by
  let R := ρ*meshRadius n
  let s := ⌊η*meshRadius n⌋₊
  let A := Finset.univ.image (points γ n y)
  have read := Pointed.origin_ring_reads R s
  rw [origin_singleton] at read
  have eq : tupleRings γ ρ η y n = ⋂ i ∈ A, shiftConfig i ⁻¹' Rim.radial R s := by
    ext; simp [tupleRings,Rim.rings,R,s,A]
  rw [eq]
  exact MeasurableSet.biInter A.countable_toSet fun i _ =>
    (measurePreserving_shiftConfig critical i).measurable (read.measurableSet (finite_euclideanDisk _))

theorem painted_count_measurable {k : ℕ} (e γ δ : ℝ) (S : Finset Index) (B : Finset Site)
    (y : Tuple k) (p : ℝ) (σ : Fin k → Bool) (n : ℕ) :
    MeasurableSet (paintedCount e γ δ S B y p σ n) := by
  let A := Finset.univ.image (points γ n y)
  let t := microRadius e (meshRadius n)
  let r := ⌊δ*meshRadius n⌋₊
  have fin : (disks t A).Finite := A.finite_toSet.biUnion fun _ _ => finite_boxAround _ _
  have meas : Measurable (tuplePaint γ δ y σ n) := by
    apply Measurable.of_eval
    intro x
    by_cases ext : x ∈ paintExterior A r
    · simp only [A,r] at ext
      simp only [tuplePaint,taggedPaint]
      simp only [ite_eq_left ext]
      exact measurable_pi_apply x
    simp only [A,r] at ext
    simp only [tuplePaint,taggedPaint,ite_eq_right ext]
    exact measurable_const
  exact meas ((before_paint_reads A r t S B γ p n).measurableSet ((touch S p n).finite_toSet.union fin))

theorem event_cauchy_all {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] (μ : Measure Ω)
    [IsFiniteMeasure μ] (A : I → ℕ → Set Ω) (all : ∀ i, eventCauchy μ (A i)) :
    eventCauchy μ (fun n => {ω | ∀ i, ω ∈ A i n}) := by
  simpa only [decide_eq_true_eq] using eventCauchy_formula μ A all (fun f => ∀ i, f i = true)

theorem one_pattern_limit {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsFiniteMeasure μ]
    (G : ℕ → Ω → Config) (law : ∀ n, MeasurePreserving (G n) μ (siteLaw critical))
    {k : ℕ} {e γ ρ δ η p : ℝ} {S : Finset Index} {B : Finset Site} {y : Tuple k}
    (cond : eventCauchy μ (fun n => G n ⁻¹' tupleRings γ ρ η y n))
    (σ : Fin k → Bool)
    (pad : ∀ i ∈ S, eventCauchy μ (fun n => G n ⁻¹' singleGuard γ δ p B y σ i n))
    (span : ∀ j, eventCauchy μ (fun n => G n ⁻¹' singleSpan e γ δ y σ j n)) :
    ∃ v, Tendsto (fun n => Bridge.mass
      (tupleRings γ ρ η y n ∩ paintedCount e γ δ S B y p σ n)) atTop (𝓝 v) := by
  have a := event_cauchy_all μ (fun i : S => fun n => G n ⁻¹' singleGuard γ δ p B y σ i n)
    (fun i => pad i i.property)
  have b := event_cauchy_all μ (fun j => fun n => G n ⁻¹' singleSpan e γ δ y σ j n) span
  have c : eventCauchy μ (fun n => G n ⁻¹' paintedCount e γ δ S B y p σ n) := by
    simp only [painted_count_split,preimage_inter]
    exact cauchy_inter μ a b
  obtain ⟨v,pay⟩ := eventCauchy_has_mass μ (cauchy_inter μ cond c)
  exact ⟨v,pay.congr fun n => (law n).measureReal_preimage
    ((tuple_ring_measurable ..).inter (painted_count_measurable ..)).nullMeasurableSet⟩

#print axioms one_pattern_limit
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
