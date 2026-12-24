import KiwiLean.S0005.HeatMode
import KiwiLean.S0005.PlanarMoments

/-! S0005. Uniform polynomial growth of the heat averages on the
unit time interval. -/
noncomputable section
namespace KiwiLean.S0005
open MeasureTheory Set Real Heat
set_option autoImplicit false

theorem heat_bound (i : Mode) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z : ℂ, ∀ s ∈ Icc (0:ℝ) 1,
      ‖∫ w, i.H (z+w) ∂planeNormal s‖ ≤ C * (1+‖z‖^(2*i.p)) := by
  let d := 2*i.p
  let g (p : Pair) : ℝ := 2^(d-1)*(1+‖planeStep 1 p‖^d)
  have hg : Integrable g normalPair :=
    ((integrable_const 1).add (planeStep_moment d)).const_mul _
  refine ⟨∫ p, g p ∂normalPair,integral_nonneg (fun _ => by unfold g; positivity),?_⟩
  intro z s hs
  rw [heat_integral,← integral_mul_const]
  apply norm_integral_le_of_norm_le (hg.mul_const _)
  filter_upwards with p
  have b : ‖ray z (√s) p‖ ≤ ‖z‖ + ‖planeStep 1 p‖ := by
    refine (norm_add_le ..).trans (add_le_add (le_refl _) ?_)
    rw [norm_mul,Complex.norm_real,Real.norm_eq_abs,abs_of_nonneg (sqrt_nonneg _)]
    have h : √s ≤ 1 := by simpa using sqrt_le_sqrt hs.2
    simpa [ξ,planeStep] using mul_le_of_le_one_left (norm_nonneg (ξ p)) h
  refine ((norm_harmonic_le d i.k _).trans (pow_le_pow_left₀ (norm_nonneg _) b d)).trans ?_
  apply (add_pow_le (norm_nonneg z) (norm_nonneg (planeStep 1 p)) d).trans
  unfold g
  rw [mul_assoc]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have hp := mul_nonneg (pow_nonneg (norm_nonneg (planeStep 1 p)) d)
    (pow_nonneg (norm_nonneg z) d)
  unfold d at *
  linarith

theorem heat_measurable (i : Mode) : Measurable (fun x : ℂ × ℝ =>
    ∫ w, i.H (x.1+w) ∂planeNormal x.2) := by
  simp_rw [heat_integral]
  have hm : Measurable (fun x : (ℂ × ℝ) × Pair => i.H (ray x.1.1 (√x.1.2) x.2)) := by
    unfold ray ξ
    fun_prop
  exact hm.stronglyMeasurable.integral_prod_right'.measurable

theorem heat_integrable (i : Mode) (z : ℂ) {t : ℝ} (ht : t ≤ 1) :
    IntegrableOn (fun s => ∫ w, i.H (z+w) ∂planeNormal s) (Icc (0:ℝ) t) := by
  obtain ⟨C,_,bound⟩ := heat_bound i
  have m := (heat_measurable i).comp (measurable_const (a := z) |>.prodMk measurable_id)
  apply (integrable_const (C*(1+‖z‖^(2*i.p)))).mono' m.aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with s hs
  exact bound z s ⟨hs.1,hs.2.trans ht⟩

#print axioms heat_bound
#print axioms heat_integrable
end KiwiLean.S0005
