import KiwiLean.P5e.RotClip
import KiwiLean.P5e.MeshLaw

/-! A finite stopped register for a holomorphic test. Only independent
increments at deterministic mesh points enter the proof. -/
namespace KiwiLean.P5e.Wedge
open MeasureTheory ProbabilityTheory Metric
noncomputable section

structure Register where
  start : ℂ
  b : ℂ
  δ : ℝ
  nonneg : 0 ≤ δ
  safe : Set ℂ
  meas : MeasurableSet safe

namespace Register
open scoped Classical
variable (R : Register)

def advance (z : ℂ) (x : Plane) :=
  if z ∈ R.safe then z + jump R.b R.δ x else z

def run (X : Trajectory) : ℕ → ℂ
  | 0 => R.start
  | n+1 => R.advance (run X n) (delta n X)

theorem advance_meas : Measurable (fun z : ℂ × Plane ↦ R.advance z.1 z.2) :=
  Measurable.ite (R.meas.preimage measurable_fst)
    (measurable_fst.add ((jump_meas R.b R.δ).comp measurable_snd)) measurable_fst

theorem run_meas (n : ℕ) : Measurable (fun X ↦ R.run X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact R.advance_meas.comp (ih.prodMk (delta_meas n))

theorem run_past (i : ℕ) (X : Trajectory) :
    R.run (past i X) i = R.run X i := by
  suffices hh : ∀ j ≤ i, R.run (past i X) j = R.run X j from hh _ le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [run,run,ih (by omega),delta,delta,show past i X (j+1) = X (j+1) from
      ite_eq_left hj,show past i X j = X j from ite_eq_left (by omega)]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → Trajectory} {N : ℕ} {h : ℝ}

omit [IsProbabilityMeasure μ] in
theorem fresh (G : GaussianMesh h N X μ) {i : ℕ} (hi : i < N) :
    IndepFun (fun ω ↦ R.run (X ω) i) (delta i ∘ X) μ := by
  have he : (fun Y ↦ R.run Y i) ∘ past i ∘ X = (fun ω ↦ R.run (X ω) i) :=
    funext fun ω ↦ R.run_past i (X ω)
  rw [← he]
  exact (G.fresh i hi).comp (R.run_meas i) measurable_id

theorem stopped_mean (G : GaussianMesh h N X μ) {F : ℂ → ℂ} {M : ℝ}
    (hf : Measurable F) (hb : ∀ w, ‖F w‖ ≤ M)
    (ha : ∀ z ∈ R.safe, ∀ w ∈ closedBall z R.δ, DifferentiableAt ℂ F w) :
    (∫ ω, F (R.run (X ω) N) ∂μ) = F R.start := by
  have hmean (z : ℂ) : (∫ x, F (R.advance z x) ∂planar h) = F z := by
    by_cases hz : z ∈ R.safe
    · simp only [advance,ite_eq_left hz]
      exact jump_mean h R.b R.nonneg hf hb (ha z hz)
    · simp [advance,hz]
  suffices ht : ∀ i ≤ N, (∫ ω, F (R.run (X ω) i) ∂μ) = F R.start from ht _ le_rfl
  intro i hi
  induction i with
  | zero => simp [run]
  | succ i ih =>
    let Y := fun ω ↦ R.run (X ω) i
    let f := fun z : ℂ × Plane ↦ F (R.advance z.1 z.2)
    have hy : Measurable Y := (R.run_meas i).comp G.meas
    have hd := (delta_meas i).comp G.meas
    have he := (R.fresh G (i := i) hi).map_prod_eq_prod_map_map
      hy.aemeasurable hd.aemeasurable
    rw [G.increments i hi] at he
    have hm : Measurable f := hf.comp R.advance_meas
    have hint : Integrable f ((μ.map Y).prod (planar h)) :=
      Integrable.of_bound hm.aestronglyMeasurable M (ae_of_all _ fun _ ↦ hb _)
    change (∫ ω, f (Y ω,(delta i ∘ X) ω) ∂μ) = _
    rw [← integral_map (hy.prodMk hd).aemeasurable hm.aestronglyMeasurable,he,
      integral_prod f hint,integral_map hy.aemeasurable hint.integral_prod_left.aestronglyMeasurable]
    change (∫ ω, ∫ x, F (R.advance (Y ω) x) ∂planar h ∂μ) = _
    simp only [hmean]
    exact ih (by omega)

#print axioms stopped_mean
end Register
end
end KiwiLean.P5e.Wedge