import KiwiLean.R007.LogCellTail
import KiwiLean.R007.ContinuousReference
import KiwiLean.P4a.WindowGrid

/-! # The log grid controls the full interval by Gaussian dyadic chaining -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch.Low
open MeasureTheory ProbabilityTheory Filter Real Gaussian KiwiLean.P4a.Isonormal KiwiLean.P4b.Dyadic
open scoped ENNReal NNReal Classical Topology RealInnerProductSpace MeasureTheory ProbabilityTheory

theorem log_mesh {K H n : ℕ} (hn : 2^n ≤ K)
    {t : ℝ} (ht : log K ≤ t) (ht' : t ≤ log H) (hH : 0 < H) :
    ∃ k : ℕ, K ≤ k ∧ k ≤ H ∧ dist t (log k) < ((2:ℝ)^n)⁻¹ := by
  have hp : (0:ℝ) < K := by exact_mod_cast (show 0 < K from lt_of_lt_of_le (by positivity) hn)
  let k := ⌊exp t⌋₊
  have low : (K:ℝ) ≤ exp t := (log_le_iff_le_exp hp).mp ht
  have high : exp t ≤ H := (le_log_iff_exp_le (by positivity)).mp ht'
  have hk : K ≤ k := Nat.le_floor low
  have hlo : (k:ℝ) ≤ exp t := Nat.floor_le (exp_pos _).le
  have hup : exp t < k + 1 := Nat.lt_floor_add_one _
  have hpk : (0:ℝ) < k := hp.trans_le (by exact_mod_cast hk)
  refine ⟨k,hk,by exact_mod_cast hlo.trans high,?_⟩
  rw [Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ((log_le_iff_le_exp hpk).mpr hlo))]
  have hf := log_le_sub_one_of_pos (div_pos (exp_pos t) hpk)
  rw [log_div (exp_pos t).ne' hpk.ne',log_exp] at hf
  apply lt_of_le_of_lt hf
  rw [sub_lt_iff_lt_add]
  apply lt_of_lt_of_le (div_lt_div_of_pos_right hup hpk)
  rw [add_div,div_self hpk.ne',one_div,add_comm]
  exact add_le_add (inv_anti₀ (by positivity) (by exact_mod_cast hn.trans hk)) le_rfl

theorem near_values {f : ℝ → ℝ} {K n : ℕ} {b c x y : ℝ} (hg : Guard K b c f)
    (hb : 0 < b) (hb' : b < 1) (hc : 0 < c)
    (hx : |x| ≤ K) (hy : |y| ≤ K) (h : dist x y < ((2:ℝ)^n)⁻¹) :
    dist (extension f x) (extension f y) ≤ (2/(1-b)+1)*c*b^n := by
  calc
    _ ≤ dist (extension f x) (f (grid n x)) + dist (f (grid n x)) (f (grid n y)) +
        dist (f (grid n y)) (extension f y) := dist_triangle4 _ _ _ _
    _ ≤ _ := (add_le_add (add_le_add ((dist_comm ..).trans_le (hg.error hb.le hb' hc.le hx n))
      (hg.near hb.le hc.le hx hy h)) (hg.error hb.le hb' hc.le hy n)).trans_eq (by ring)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Driving →ₗᵢ[ℝ] (Lp ℝ 2 P)}

theorem load_guard (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    {b : ℝ} (hb : 0 < b) (he : b^2 = (2:ℝ)^(-(1:ℝ))) (q : ℕ) :
    Bound (fun t ω => J (load t) ω) P b q (moment q) := by
  let _ : IsProbabilityMeasure P := (law 0).hasGaussianLaw.isProbabilityMeasure
  refine gaussian_bound (eval_process law load) (fun _ => eval_mean law _) ?_ hb he q
  intro s t
  have hv (u : ℝ) : Var[⇑(J (load u));P] = 1 := by
    rw [←covariance_self (eval_meas J _).aemeasurable,eval_cov law,load_inner]
    simp [Gaussian.covariance]
  rw [variance_fun_sub (Lp.memLp _) (Lp.memLp _),hv,hv,eval_cov law,load_inner,mul_one,rpow_two]
  linarith only [increment_control s t]

theorem extension_load (law : ∀ u, HasLaw ⇑(J u) (gaussianReal 0 (‖u‖₊^2)) P)
    (x : ℝ) :
    ∀ᵐ ω ∂P, extension (fun t => J (load t) ω) x = J (load x) ω := by
  obtain ⟨B,_,hc,he⟩ := continuous_white_field law
  filter_upwards [he x,ae_all_iff.mpr (fun n => he (grid n x))] with ω hx hg
  rw [hx,extension]
  apply Tendsto.limUnder_eq
  simp_rw [hg]
  exact ((hc ω).tendsto x).comp (grid_limit x)

#print axioms load_guard
#print axioms extension_load
end KiwiLean.R007.Switch.Low
