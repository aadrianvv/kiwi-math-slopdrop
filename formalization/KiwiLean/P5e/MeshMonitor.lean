import KiwiLean.P5e.OrderedMesh

/-! A bounded test run on a planar Gaussian mesh. Each register update
is made at the current position, before the next independent increment. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory Real
noncomputable section

structure Monitor (α : Type) [MeasurableSpace α] (h : ℝ) where
  start : α
  feed : α → Plane → α
  test : α → Plane → ℝ
  B : ℝ
  feed_meas : Measurable (Function.uncurry feed)
  test_meas : Measurable (Function.uncurry test)
  bounds : ∀ a x, 0 ≤ test a x ∧ test a x ≤ B
  move : ∀ a x, decay h * (∫ y, test (feed a x) (x+y) ∂planar h) ≤ test a x

namespace Monitor
variable {α : Type} [MeasurableSpace α] {h : ℝ} (D : Monitor α h)

def run (X : Trajectory) : ℕ → α
  | 0 => D.start
  | n+1 => D.feed (run X n) (X n)

def seen (n : ℕ) (X : Trajectory) := (D.run X (n+1),X n)

theorem run_meas (n : ℕ) : Measurable (fun X ↦ D.run X n) := by
  induction n with
  | zero => exact measurable_const
  | succ n ih => exact D.feed_meas.comp (ih.prodMk (measurable_pi_apply n))

theorem seen_meas (n : ℕ) : Measurable (D.seen n) :=
  (D.run_meas (n+1)).prodMk (measurable_pi_apply n)

theorem seen_past (i : ℕ) (X : Trajectory) : D.seen i (past i X) = D.seen i X := by
  have he (j : ℕ) (hj : j ≤ i+1) : D.run (past i X) j = D.run X j := by
    induction j with
    | zero => rfl
    | succ j ih =>
      rw [run,run,ih (by omega),show past i X j = X j from ite_eq_left (by omega)]
  exact Prod.ext (he _ le_rfl) (ite_eq_left le_rfl)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Trajectory} {N i : ℕ} (G : GaussianMesh h N X μ)

theorem integrable (hm : Measurable X) (i : ℕ) :
    Integrable (fun ω ↦ D.test (D.run (X ω) i) (X ω i)) μ := by
  have hv := D.test_meas.comp (((D.run_meas i).prodMk (measurable_pi_apply i)).comp hm)
  refine Integrable.of_bound hv.aestronglyMeasurable D.B (ae_of_all _ fun ω ↦ ?_)
  exact (Real.norm_of_nonneg (D.bounds _ _).1).le.trans (D.bounds _ _).2

include G

theorem next_integral (hi : i < N) {f : (α × Plane) × Plane → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ C) :
    (∫ ω, f (D.seen i (X ω),delta i (X ω)) ∂μ) =
      ∫ ω, ∫ y, f (D.seen i (X ω),y) ∂planar h ∂μ := by
  have hy := (D.seen_meas i).comp G.meas
  have hd := (delta_meas i).comp G.meas
  have he : IndepFun (D.seen i ∘ X) (delta i ∘ X) μ := by
    rw [← show D.seen i ∘ past i ∘ X = D.seen i ∘ X from funext (fun ω ↦ D.seen_past i (X ω))]
    exact (G.fresh i hi).comp (D.seen_meas i) measurable_id
  have hj := he.map_prod_eq_prod_map_map hy.aemeasurable hd.aemeasurable
  rw [G.increments i hi] at hj
  have hint : Integrable f ((μ.map (D.seen i ∘ X)).prod (planar h)) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  change (∫ ω, f ((D.seen i ∘ X) ω,(delta i ∘ X) ω) ∂μ) = _
  rw [← integral_map (hy.prodMk hd).aemeasurable hf.aestronglyMeasurable,hj,
    integral_prod f hint,integral_map hy.aemeasurable hint.integral_prod_left.aestronglyMeasurable]
  rfl

theorem step (hi : i < N) :
    decay h * (∫ ω, D.test (D.run (X ω) (i+1)) (X ω (i+1)) ∂μ) ≤
      ∫ ω, D.test (D.run (X ω) i) (X ω i) ∂μ := by
  let f (z : (α × Plane) × Plane) := D.test z.1.1 (z.1.2+z.2)
  have hf : Measurable f := D.test_meas.comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  have hb (z : (α × Plane) × Plane) : ‖f z‖ ≤ D.B :=
    (Real.norm_of_nonneg (D.bounds z.1.1 (z.1.2+z.2)).1).le.trans (D.bounds _ _).2
  have he (ω : Ω) : D.test (D.run (X ω) (i+1)) (X ω (i+1)) =
      f (D.seen i (X ω),delta i (X ω)) :=
    congrArg (D.test (D.run (X ω) (i+1)))
      (show X ω (i+1) = X ω i+(X ω (i+1)-X ω i) by abel)
  simp_rw [he]
  rw [D.next_integral G hi hf hb,← integral_const_mul]
  have hy := (D.seen_meas i).comp G.meas
  have hm : Measurable (fun ω ↦ ∫ y, f (D.seen i (X ω),y) ∂planar h) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable.comp hy
  have hint : Integrable (fun ω ↦ ∫ y, f (D.seen i (X ω),y) ∂planar h) μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable D.B (ae_of_all _ fun ω ↦ ?_)
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ hb (D.seen i (X ω),y))
      |>.trans_eq (by simp)
  exact integral_mono (hint.const_mul _) (D.integrable G.meas i)
    (fun ω ↦ D.move (D.run (X ω) i) (X ω i))

theorem bound (hh : 0 < h) (ht : (N:ℝ)*h = 1) {A : ℝ}
    (ha : ∀ᵐ ω ∂μ, D.test D.start (X ω 0) ≤ A)
    {S : Set Trajectory} {T : Set α} (hm : MeasurableSet T)
    (hs : ∀ x ∈ S, D.run x (N+1) ∈ T)
    (hT : ∀ a x, D.feed a x ∈ T → 1 ≤ D.test a x) :
    μ.real (X ⁻¹' S) ≤ exp 1 * A := by
  have hd (i : ℕ) (hi : i ≤ N) :
      decay h ^ i * (∫ ω, D.test (D.run (X ω) i) (X ω i) ∂μ) ≤ A := by
    induction i with
    | zero =>
      rw [pow_zero,one_mul]
      exact (integral_mono_ae (D.integrable G.meas 0) (integrable_const A) ha).trans_eq (by simp)
    | succ i ih =>
      rw [pow_succ,mul_assoc]
      exact (mul_le_mul_of_nonneg_left (D.step G hi)
        (pow_nonneg (decay_pos hh).le i)).trans (ih (by omega))
  let U := {ω | D.run (X ω) (N+1) ∈ T}
  have hu : MeasurableSet U := hm.preimage (f := (fun x ↦ D.run x (N+1)) ∘ X)
    ((D.run_meas (N+1)).comp G.meas)
  have hi : μ.real U ≤ ∫ ω, D.test (D.run (X ω) N) (X ω N) ∂μ := by
    rw [← integral_indicator_one hu]
    refine integral_mono ((integrable_const _).indicator hu) (D.integrable G.meas N) (fun ω ↦ ?_)
    by_cases hw : ω ∈ U
    · rw [Set.indicator_of_mem hw]
      exact hT _ _ hw
    rw [Set.indicator_of_notMem hw]
    exact (D.bounds _ _).1
  have hb := (mul_le_mul (decay_min hh ht.le) hi measureReal_nonneg
    (pow_nonneg (decay_pos hh).le N)).trans (hd N le_rfl)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at hb
  exact (measureReal_mono (show X ⁻¹' S ⊆ U from fun _ hw ↦ hs _ hw)
    (measure_ne_top μ _)).trans hb

end Monitor
#print axioms Monitor.bound
end
end KiwiLean.P5e