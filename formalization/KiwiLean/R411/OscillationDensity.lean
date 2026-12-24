import KiwiLean.R411.OscillationChord
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! # The oscillation bound for decreasing densities singular at zero -/
noncomputable section
namespace KiwiLean.R411.Oscillation
open MeasureTheory Set Real intervalIntegral Filter
open scoped Topology

theorem norm_wave (x : ℝ) : ‖wave x‖ = 1 := Complex.norm_exp_I_mul_ofReal _

theorem unbounded_density {d : ℝ → ℝ} {b c : ℝ} (hb : 0 ≤ b) (hc : 0 ≤ c)
    (hmon : AntitoneOn d (Ioi 0)) (hd : ∀ x, 0 < x → 0 ≤ d x)
    (hi : IntegrableOn d (Ioc 0 b))
    (size : ∀ x, 0 < x → d x * √x ≤ c) :
    ‖∫ x in Ioc (0:ℝ) b, d x • wave x‖ ≤ c * 2.78 := by
  let f (n : ℕ) (x : ℝ) := if 0 < x then min (n:ℝ) (d x) else (n:ℝ)
  let F (n : ℕ) (x : ℝ) := f n x • wave x
  have mono (n : ℕ) : AntitoneOn (f n) (Icc 0 b) := by
    intro x hx y hy le
    unfold f
    by_cases h : 0 < x
    · rw [ite_eq_left (h.trans_le le),ite_eq_left h]
      exact min_le_min le_rfl (hmon h (h.trans_le le) le)
    · rw [ite_eq_right h]
      split <;> first | exact min_le_left _ _ | exact le_rfl
  have nonneg (n : ℕ) (x : ℝ) : 0 ≤ f n x := by
    unfold f
    split_ifs with h
    · exact le_min (by positivity) (hd _ h)
    · positivity
  have le (n : ℕ) {x : ℝ} (hx : 0 < x) : f n x ≤ d x := by
    rw [show f n x = min (n:ℝ) (d x) from ite_eq_left hx]
    exact min_le_right _ _
  have bound (n : ℕ) : ‖∫ x in Ioc (0:ℝ) b, F n x‖ ≤ c * 2.78 := by
    rw [← integral_of_le hb]
    exact density_bound hb hc (mono n) (nonneg n b) fun x hx =>
      (mul_le_mul_of_nonneg_right (le n hx.1) (sqrt_nonneg _)).trans (size x hx.1)
  have lim : Tendsto (fun n => ∫ x in Ioc (0:ℝ) b, F n x) atTop
      (𝓝 (∫ x in Ioc (0:ℝ) b, d x • wave x)) := by
    refine tendsto_integral_of_dominated_convergence d ?_ hi ?_ ?_
    · intro n
      exact (((mono n).integrableOn_isCompact isCompact_Icc).mono_set Ioc_subset_Icc_self
        |>.aestronglyMeasurable).smul wave_cont.aestronglyMeasurable
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      unfold F
      rw [norm_smul,norm_wave,mul_one,Real.norm_of_nonneg (nonneg _ _)]
      exact le n hx.1
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [tendsto_natCast_atTop_atTop.eventually (eventually_ge_atTop (d x))] with n hn
      simp only [F,f,ite_eq_left hx.1,min_eq_right hn]
  exact le_of_tendsto lim.norm (Eventually.of_forall bound)

#print axioms unbounded_density
end KiwiLean.R411.Oscillation
