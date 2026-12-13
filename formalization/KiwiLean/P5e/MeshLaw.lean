import KiwiLean.P5e.OrderedRegister
import Mathlib.Probability.Independence.Basic
import Mathlib.MeasureTheory.Integral.Indicator

/-! Finite mesh law and a deterministic-index tower rule. Only
independence from the already observed positions is needed. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory
noncomputable section

abbrev Trajectory := ℕ → Plane

def past (i : ℕ) (X : Trajectory) : Trajectory :=
  fun j ↦ if j ≤ i then X j else 0

def delta (i : ℕ) (X : Trajectory) := X (i+1)-X i

structure GaussianMesh (h : ℝ) (N : ℕ) {Ω : Type*} [MeasurableSpace Ω]
    (X : Ω → Trajectory) (μ : Measure Ω) : Prop where
  meas : Measurable X
  increments : ∀ i < N, μ.map (delta i ∘ X) = planar h
  fresh : ∀ i < N, IndepFun (past i ∘ X) (delta i ∘ X) μ

theorem advance_meas (a : ℝ) (k : ℕ) (c : Trajectory) :
    Measurable (fun z : ℕ × Plane ↦ advance a k c z.1 z.2) := by
  refine measurable_from_prod_countable_right fun j ↦ ?_
  have hm : Measurable (fun x : Plane ↦ radial (x-c j)) := by unfold radial; fun_prop
  have he : MeasurableSet {x : Plane | j ≤ k ∧ radial (x-c j) ≤ a} := by
    rw [Set.ofPred_and]
    exact (MeasurableSet.const (j ≤ k)).inter (measurableSet_le hm measurable_const)
  exact Measurable.ite he (show Measurable (fun _ : Plane ↦ j+1) from measurable_const)
    (show Measurable (fun _ : Plane ↦ j) from measurable_const)

theorem cursor_meas (a : ℝ) (k : ℕ) (c : Trajectory) (i : ℕ) :
    Measurable (fun X ↦ cursor a k c X i) := by
  induction i with
  | zero => exact measurable_const
  | succ i ih => exact (advance_meas a k c).comp (ih.prodMk (measurable_pi_apply i))

theorem cursor_past (a : ℝ) (k : ℕ) (c X : Trajectory) (i : ℕ) :
    cursor a k c (past i X) (i+1) = cursor a k c X (i+1) := by
  suffices hh : ∀ j ≤ i+1, cursor a k c (past i X) j = cursor a k c X j from hh _ le_rfl
  intro j hj
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [cursor,cursor,ih (by omega),show past i X j = X j from ite_eq_left (by omega)]

def observed (a : ℝ) (k : ℕ) (c : Trajectory) (i : ℕ) (X : Trajectory) :=
  (cursor a k c X (i+1),X i)

theorem observed_meas (a : ℝ) (k : ℕ) (c : Trajectory) (i : ℕ) :
    Measurable (observed a k c i) :=
  (cursor_meas a k c (i+1)).prodMk (measurable_pi_apply i)

theorem delta_meas (i : ℕ) : Measurable (delta i) :=
  (measurable_pi_apply (i+1)).sub (measurable_pi_apply i)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Trajectory} {N i : ℕ} {a h : ℝ}

omit [IsProbabilityMeasure μ] in
theorem GaussianMesh.fresh_observed (G : GaussianMesh h N X μ) (hi : i < N)
    (a : ℝ) (k : ℕ) (c : Trajectory) :
    IndepFun (observed a k c i ∘ X) (delta i ∘ X) μ := by
  have he : observed a k c i ∘ past i ∘ X = observed a k c i ∘ X := by
    funext ω
    exact Prod.ext (cursor_past a k c (X ω) i) (ite_eq_left le_rfl)
  rw [← he]
  exact (G.fresh i hi).comp (observed_meas a k c i) measurable_id

theorem GaussianMesh.next_integral (G : GaussianMesh h N X μ) (hi : i < N)
    (a : ℝ) (k : ℕ) (c : Trajectory) {f : (ℕ × Plane) × Plane → ℝ} {C : ℝ}
    (hf : Measurable f) (hb : ∀ z, ‖f z‖ ≤ C) :
    (∫ ω, f (observed a k c i (X ω),delta i (X ω)) ∂μ) =
      ∫ ω, ∫ y, f (observed a k c i (X ω),y) ∂planar h ∂μ := by
  have hy := (observed_meas a k c i).comp G.meas
  have hd := (delta_meas i).comp G.meas
  have he := (G.fresh_observed hi a k c).map_prod_eq_prod_map_map
    hy.aemeasurable hd.aemeasurable
  rw [G.increments i hi] at he
  have hint : Integrable f ((μ.map (observed a k c i ∘ X)).prod (planar h)) :=
    Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)
  change (∫ ω, f ((observed a k c i ∘ X) ω,(delta i ∘ X) ω) ∂μ) = _
  rw [← integral_map (hy.prodMk hd).aemeasurable hf.aestronglyMeasurable,he,
    integral_prod f hint,integral_map hy.aemeasurable hint.integral_prod_left.aestronglyMeasurable]
  rfl

#print axioms GaussianMesh.next_integral
end
end KiwiLean.P5e