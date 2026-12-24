import KiwiLean.R404.GridDifferences
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic

/-! R404 / FISHER §4: Fourier inversion on the unnormalized lattice shell
measure, with the exact forward-difference multiplier. -/

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Real Topology

namespace KiwiLean.R404

/-- The non-normalized characteristic function of a lattice mass. -/
def shellCharacteristic (p : ℕ → ℝ) (θ : ℝ) : ℂ :=
  ∑' m, (p m : ℂ) * Complex.exp ((θ : ℂ) * ((m : ℂ) * I))

/-- The frequency measure before dividing by 2π. -/
def angleMeasure : Measure ℝ := volume.restrict (Ioc (-π) π)

def latticePhase (θ : ℝ) (n : ℕ) : ℂ :=
  Complex.exp ((θ : ℂ) * ((n : ℂ) * I))

def diffMultiplier (θ : ℝ) : ℂ := latticePhase (-θ) 1 - 1

@[simp] theorem norm_latticePhase (θ : ℝ) (n : ℕ) : ‖latticePhase θ n‖ = 1 := by
  unfold latticePhase
  rw [Complex.norm_exp]
  simp [mul_re, mul_im]

theorem continuous_latticePhase (n : ℕ) : Continuous (fun θ => latticePhase θ n) := by
  unfold latticePhase
  fun_prop

theorem continuous_shellCharacteristic {p : ℕ → ℝ} (hp : Summable (fun n => |p n|)) :
    Continuous (shellCharacteristic p) := by
  change Continuous (fun θ => ∑' m, (p m : ℂ) * latticePhase θ m)
  refine continuous_tsum (fun m => continuous_const.mul (continuous_latticePhase m)) hp ?_
  intro m θ
  rw [norm_mul, norm_latticePhase, mul_one, Complex.norm_real, Real.norm_eq_abs]

private theorem phase_derivative (k : ℂ) (x : ℝ) :
    HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * k))
      (Complex.exp ((x : ℂ) * k) * k) x := by
  simpa only [id_eq, one_mul, ofReal_one] using! (((hasDerivAt_id x).ofReal_comp.mul_const k).cexp)

private theorem phase_product (m n : ℕ) (θ : ℝ) :
    latticePhase θ m * latticePhase (-θ) n =
      Complex.exp ((θ : ℂ) * (((m : ℂ) - n) * I)) := by
  unfold latticePhase
  rw [← Complex.exp_add, Complex.ofReal_neg]
  congr 1
  ring

private theorem phase_orthogonality (m n : ℕ) :
    (∫ θ, latticePhase θ m * latticePhase (-θ) n ∂angleMeasure) =
      if m = n then ((2 * π : ℝ) : ℂ) else 0 := by
  by_cases h : m = n
  · subst n
    simp only [phase_product, sub_self, zero_mul, mul_zero, Complex.exp_zero, ite_true]
    have hπ : -π ≤ π := by linarith [Real.pi_pos]
    simp [angleMeasure, integral_const, Real.volume_real_Ioc_of_le hπ,
      sub_neg_eq_add, two_mul, Complex.real_smul]
  rw [ite_eq_right h]
  let k : ℂ := ((m : ℂ) - n) * I
  have hk : k ≠ 0 := mul_ne_zero (sub_ne_zero.mpr (by exact_mod_cast h)) Complex.I_ne_zero
  have hderiv (θ : ℝ) :
      HasDerivAt (fun t : ℝ => Complex.exp ((t : ℂ) * k) / k)
        (Complex.exp ((θ : ℂ) * k)) θ := by
    simpa [div_eq_mul_inv, mul_assoc, hk] using (phase_derivative k θ).mul_const k⁻¹
  have he : Complex.exp ((π : ℝ) * k) = Complex.exp (((-π : ℝ) : ℂ) * k) := by
    have hz : ((π : ℝ) : ℂ) * k =
        ((-π : ℝ) : ℂ) * k + (((m : ℤ) - n : ℤ) : ℂ) * (2 * π * I) := by
      unfold k
      push_cast
      ring
    rw [hz, Complex.exp_add, Complex.exp_int_mul_two_pi_mul_I, mul_one]
  simp_rw [phase_product]
  change (∫ θ in Ioc (-π) π, Complex.exp ((θ : ℂ) * k)) = 0
  rw [← intervalIntegral.integral_of_le (by linarith [Real.pi_pos] : -π ≤ π)]
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun θ _ => hderiv θ)
    ((show Continuous (fun θ : ℝ => Complex.exp ((θ : ℂ) * k)) by fun_prop).intervalIntegrable _ _),
    he, sub_self]

/-- Recover exactly the original (not conditional-on-shell) mass. The ℓ¹
condition is all that inversion uses. The integer argument is automatic. -/
theorem lattice_inversion {p : ℕ → ℝ} (hp : Summable (fun n => |p n|)) (n : ℕ) :
    (p n : ℂ) = (∫ θ, shellCharacteristic p θ * latticePhase (-θ) n ∂angleMeasure) /
      ((2 * π : ℝ) : ℂ) := by
  let F (m : ℕ) (θ : ℝ) := (p m : ℂ) * (latticePhase θ m * latticePhase (-θ) n)
  have hc (m : ℕ) : Continuous (F m) := by
    exact continuous_const.mul ((continuous_latticePhase m).mul
      ((continuous_latticePhase n).comp continuous_neg))
  have hπ : -π ≤ π := by linarith [Real.pi_pos]
  have hi : ∀ m, Integrable (F m) angleMeasure := fun m =>
    ((hc m).intervalIntegrable (-π) π).1
  have hn (m : ℕ) (θ : ℝ) : ‖F m θ‖ = |p m| := by
    simp [F, Complex.norm_real, Real.norm_eq_abs]
  have hs : Summable (fun m => ∫ θ, ‖F m θ‖ ∂angleMeasure) := by
    simp_rw [hn]
    simp only [integral_const, angleMeasure, Measure.restrict_apply_univ, measureReal_def]
    exact hp.mul_left _
  have hx (θ : ℝ) :
      shellCharacteristic p θ * latticePhase (-θ) n = ∑' m, F m θ := by
    unfold shellCharacteristic
    rw [← tsum_mul_right]
    simp [F, latticePhase, mul_assoc]
  have hterm (m : ℕ) : (∫ θ, F m θ ∂angleMeasure) =
      if m = n then (p n : ℂ) * ((2 * π : ℝ) : ℂ) else 0 := by
    unfold F
    rw [integral_const_mul, phase_orthogonality]
    split_ifs with h
    · simp [h]
    · simp
  rw [show (fun θ => shellCharacteristic p θ * latticePhase (-θ) n) = fun θ => ∑' m, F m θ from funext hx,
    ← integral_tsum_of_summable_integral_norm hi hs]
  simp_rw [hterm]
  rw [tsum_ite_eq]
  exact (mul_div_cancel_right₀ _ (by exact_mod_cast (ne_of_gt (by positivity : 0 < 2 * π)))).symm

@[simp] theorem latticePhase_succ (θ : ℝ) (n : ℕ) :
    latticePhase θ (n+1) = latticePhase θ n * latticePhase θ 1 := by
  unfold latticePhase
  rw [← Complex.exp_add]
  push_cast
  congr 1
  ring

/-- Exact forward-difference multiplier, including the sign. -/
theorem lattice_diff_inversion {p : ℕ → ℝ} (hp : Summable (fun n => |p n|)) (j n : ℕ) :
    (diff j p n : ℂ) =
      (∫ θ, (diffMultiplier θ) ^ j * shellCharacteristic p θ * latticePhase (-θ) n
        ∂angleMeasure) / ((2 * π : ℝ) : ℂ) := by
  have hi (j n : ℕ) :
      Integrable (fun θ => (diffMultiplier θ) ^ j * shellCharacteristic p θ *
        latticePhase (-θ) n) angleMeasure := by
    have hm : Continuous diffMultiplier :=
      ((continuous_latticePhase 1).comp continuous_neg).sub continuous_const
    have hc := ((hm.pow j).mul (continuous_shellCharacteristic hp)).mul
      ((continuous_latticePhase n).comp continuous_neg)
    exact (hc.intervalIntegrable (-π) π).1
  induction j generalizing n with
  | zero => simpa [diff] using lattice_inversion hp n
  | succ j ih =>
    rw [diff, Complex.ofReal_sub, ih, ih, ← sub_div, ← integral_sub (hi j (n+1)) (hi j n)]
    congr 1
    apply integral_congr_ae
    filter_upwards with θ
    unfold diffMultiplier
    rw [latticePhase_succ (-θ) n, pow_succ]
    ring

/-- The cancellation at zero is gained by the multiplier, not by
subtracting the transform's zeroth moment. -/
theorem norm_diffMultiplier_le (θ : ℝ) : ‖diffMultiplier θ‖ ≤ |θ| := by
  have h :=
    (convex_univ : Convex ℝ (univ : Set ℝ)).norm_image_sub_le_of_norm_deriv_le
      (f := fun x : ℝ => Complex.exp ((x : ℂ) * I)) (C := 1)
      (fun x _ => (phase_derivative I x).differentiableAt) (fun x _ => by
        rw [(phase_derivative I x).deriv, norm_mul, Complex.norm_exp_ofReal_mul_I, norm_I, mul_one])
      (show (0 : ℝ) ∈ univ from mem_univ _) (show -θ ∈ univ from mem_univ _)
  simpa [diffMultiplier, latticePhase, norm_sub_rev, Real.norm_eq_abs] using h

#print axioms lattice_inversion
#print axioms lattice_diff_inversion
#print axioms norm_diffMultiplier_le

end KiwiLean.R404
