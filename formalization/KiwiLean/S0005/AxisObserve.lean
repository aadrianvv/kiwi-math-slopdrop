import KiwiLean.S0005.AxisApprox

/-! # From integer frequencies to arbitrary continuous tests

The time weight may be random. Only pathwise integrability is required,
so there is no deterministic restriction on the radius. -/
noncomputable section
namespace KiwiLean.S0005.Axis
open Set Fold Filter Topology MeasureTheory
set_option autoImplicit false

abbrev time := volume.restrict (Icc (0:ℝ) 1)

theorem integrable_test {z : ℝ → ℂ} {x : ℝ → Segment} (mz : Integrable z time)
    (mx : Measurable x) (f : C(Segment,ℂ)) :
    Integrable (fun t => z t * f (x t)) time := by
  apply (mz.norm.mul_const ‖f‖).mono'
    (mz.aestronglyMeasurable.mul (f.continuous.measurable.comp mx).aestronglyMeasurable)
  filter_upwards with t
  rw [Pi.mul_apply,Function.comp_apply,norm_mul]
  exact mul_le_mul_of_nonneg_left (f.norm_coe_le_norm _) (norm_nonneg _)

theorem limit_test {z : ℝ → ℂ} {x : ℝ → Segment} (mz : Integrable z time)
    (mx : Measurable x) {f : ℕ → C(Segment,ℂ)} {g : C(Segment,ℂ)}
    (lim : Tendsto f atTop (𝓝 g)) :
    Tendsto (fun n => ∫ t, z t * f n (x t) ∂time) atTop
      (𝓝 (∫ t, z t * g (x t) ∂time)) := by
  let C := ‖g‖ + 1
  have c := lim.norm.eventually (eventually_le_nhds (show ‖g‖ < C by unfold C; linarith))
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖z t‖*C)
  · exact Eventually.of_forall fun n => (integrable_test mz mx (f n)).aestronglyMeasurable
  · filter_upwards [c] with n hn
    filter_upwards with t
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left ((f n).norm_coe_le_norm _ |>.trans hn) (norm_nonneg _)
  · exact mz.norm.mul_const _
  filter_upwards with t
  exact tendsto_const_nhds.mul ((show Continuous (fun u : C(Segment,ℂ) => u (x t)) by fun_prop).continuousAt.tendsto.comp lim)

variable {Ω Y : Type*} [MeasurableSpace Ω] [MeasurableSpace Y]
    {μ : Measure Ω} {g : Ω → Y} {x : ℝ → Ω → Segment} {z : ℝ → Ω → ℂ}

def seen (μ : Measure Ω) (g : Ω → Y) (z : ℝ → Ω → ℂ) (x : ℝ → Ω → Segment)
    (f : C(Segment,ℂ)) :=
  Recoverable μ g (fun ω => ∫ t, z t ω * f (x t ω) ∂time)

theorem see_continuous (mz : ∀ᵐ ω ∂μ, Integrable (fun t => z t ω) time)
    (mx : ∀ ω, Measurable (fun t => x t ω))
    (base : ∀ k, seen μ g z x (character k)) (f : C(Segment,ℂ)) : seen μ g z x f := by
  refine character_dense base ?_ ?_ ?_ f
  · intro a b ha hb
    apply (Recoverable.add ha hb).congr
    filter_upwards [mz] with ω m
    simp only [ContinuousMap.add_apply,mul_add]
    exact (integral_add (integrable_test m (mx ω) a) (integrable_test m (mx ω) b)).symm
  · intro c a ha
    apply ((Recoverable.const c).mul ha).congr
    filter_upwards with ω
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with t
    simp only [ContinuousMap.smul_apply,smul_eq_mul]
    ring
  intro u v h lim
  apply Recoverable.limit h
  filter_upwards [mz] with ω m
  exact limit_test m (mx ω) lim

#print axioms see_continuous
end KiwiLean.S0005.Axis
