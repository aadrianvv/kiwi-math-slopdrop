import KiwiLean.P5e.MeshLaw

/-! Ordered disk hits on a deterministic Gaussian mesh. Each
completed transition costs one logarithmic deficit; the overall
time discount is removed only once, at terminal time. -/
namespace KiwiLean.P5e
open MeasureTheory ProbabilityTheory Real
noncomputable section

def value (N k : ℕ) (a h : ℝ) (c : Trajectory) (i : ℕ) (X : Trajectory) :=
  token N k a h c (cursor a k c X i) (X i)

def completed (a : ℝ) (k N : ℕ) (c : Trajectory) :=
  {X : Trajectory | k < cursor a k c X (N+1)}

theorem completed_meas (a : ℝ) (k N : ℕ) (c : Trajectory) :
    MeasurableSet (completed a k N c) :=
  measurableSet_lt measurable_const (cursor_meas a k c (N+1))

theorem token_joint (N k : ℕ) (a h : ℝ) (c : Trajectory) :
    Measurable (fun z : ℕ × Plane ↦ token N k a h c z.1 z.2) :=
  measurable_from_prod_countable_right (token_measurable N k a h c)

theorem value_meas (N k : ℕ) (a h : ℝ) (c : Trajectory) (i : ℕ) :
    Measurable (value N k a h c i) :=
  (token_joint N k a h c).comp ((cursor_meas a k c i).prodMk (measurable_pi_apply i))

namespace Mesh
variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
  {X : Ω → Trajectory} {N i k : ℕ} {a h : ℝ} {c : Trajectory}
  (H : Mesh a h N) (G : GaussianMesh h N X μ)
include H

theorem final_indicator (hs : Separated a k c) (x : Trajectory) :
    (completed a k N c).indicator (fun _ ↦ (1:ℝ)) x ≤ value N k a h c N x := by
  by_cases hx : x ∈ completed a k N c
  · rw [Set.indicator_of_mem hx]
    have he := H.token_advance hs (cursor a k c x N) (x N)
    change k < cursor a k c x (N+1) at hx
    rw [cursor] at hx
    rw [token,ite_eq_right (Nat.ne_of_gt (Nat.zero_le k |>.trans_lt hx)),ite_eq_right hx.not_ge] at he
    exact he
  rw [Set.indicator_of_notMem hx]
  exact (H.token_bound _ _ _ _).1

include G

theorem value_integrable (k : ℕ) (c : Trajectory) (i : ℕ) :
    Integrable (fun ω ↦ value N k a h c i (X ω)) μ := by
  refine Integrable.of_bound ((value_meas N k a h c i).comp G.meas).aestronglyMeasurable
    (cap N a h) (ae_of_all _ fun ω ↦ ?_)
  have hh := H.token_bound k c (cursor a k c (X ω) i) (X ω i)
  exact (Real.norm_of_nonneg hh.1).le.trans hh.2

theorem value_step (hs : Separated a k c) (hi : i < N) :
    decay h * (∫ ω, value N k a h c (i+1) (X ω) ∂μ) ≤
      ∫ ω, value N k a h c i (X ω) ∂μ := by
  let f (z : (ℕ × Plane) × Plane) := token N k a h c z.1.1 (z.1.2+z.2)
  have hf : Measurable f := (token_joint N k a h c).comp
    (measurable_fst.fst.prodMk (measurable_fst.snd.add measurable_snd))
  have hb (z : (ℕ × Plane) × Plane) : ‖f z‖ ≤ cap N a h := by
    have hh := H.token_bound k c z.1.1 (z.1.2+z.2)
    exact (Real.norm_of_nonneg hh.1).le.trans hh.2
  have he (ω : Ω) : value N k a h c (i+1) (X ω) =
      f (observed a k c i (X ω),delta i (X ω)) := by
    change _ = token N k a h c (cursor a k c (X ω) (i+1))
      (X ω i+(X ω (i+1)-X ω i))
    exact congrArg (token N k a h c (cursor a k c (X ω) (i+1)))
      (show X ω (i+1) = X ω i+(X ω (i+1)-X ω i) by abel)
  simp_rw [he]
  rw [G.next_integral hi a k c hf hb,← integral_const_mul]
  have hy := (observed_meas a k c i).comp G.meas
  have hm : Measurable (fun ω ↦ ∫ y, f (observed a k c i (X ω),y) ∂planar h) :=
    hf.stronglyMeasurable.integral_prod_right'.measurable.comp hy
  have hint : Integrable (fun ω ↦ ∫ y, f (observed a k c i (X ω),y) ∂planar h) μ := by
    refine Integrable.of_bound hm.aestronglyMeasurable (cap N a h)
      (ae_of_all _ fun ω ↦ ?_)
    exact norm_integral_le_of_norm_le_const (ae_of_all _ fun y ↦ hb (observed a k c i (X ω),y))
      |>.trans_eq (by simp)
  refine integral_mono (hint.const_mul _) (H.value_integrable G k c i) (fun ω ↦ ?_)
  exact (H.token_average k c (cursor a k c (X ω) (i+1)) (X ω i)).trans
    (H.token_advance hs (cursor a k c (X ω) i) (X ω i))

theorem discounted (hs : Separated a k c) (hi : i ≤ N) :
    decay h ^ i * (∫ ω, value N k a h c i (X ω) ∂μ) ≤ q N a h ^ k := by
  induction i with
  | zero => simp [value,cursor,token]
  | succ i ih =>
    rw [pow_succ,mul_assoc]
    exact (mul_le_mul_of_nonneg_left (H.value_step G hs hi)
      (pow_nonneg (decay_pos H.pos).le i)).trans (ih (by omega))

theorem completed_bound (hs : Separated a k c) :
    μ.real (X ⁻¹' completed a k N c) ≤ exp 1 * (1-drop/budget a)^k := by
  have hm := (completed_meas a k N c).preimage G.meas
  have hh : μ.real (X ⁻¹' completed a k N c) ≤ ∫ ω, value N k a h c N (X ω) ∂μ := by
    rw [← integral_indicator_one hm]
    exact integral_mono ((integrable_const _).indicator hm) (H.value_integrable G k c N)
      (fun ω ↦ H.final_indicator hs (X ω))
  have hd := decay_min H.pos H.total.le
  have he := (mul_le_mul hd hh measureReal_nonneg (pow_nonneg (decay_pos H.pos).le N)).trans
    (H.discounted G hs le_rfl)
  rw [exp_neg,inv_mul_le_iff₀ (exp_pos _)] at he
  exact he.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ H.q_pos.le H.q_loss k)
    (exp_pos _).le)

theorem ordered_bound (hs : Separated a k c) :
    μ.real {ω | Ordered a k N c (X ω)} ≤ exp 1 * (1-drop/budget a)^k :=
  (measureReal_mono (show {ω | Ordered a k N c (X ω)} ⊆ X ⁻¹' completed a k N c from
    fun _ hw ↦ Ordered.finished hw) (measure_ne_top μ _)).trans (H.completed_bound G hs)

end Mesh
#print axioms Mesh.completed_bound
#print axioms Mesh.ordered_bound
end
end KiwiLean.P5e