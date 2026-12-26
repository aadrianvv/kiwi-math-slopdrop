import KiwiLean.S0003.PolarTrial
import KiwiLean.S0003.RadialPower

/-! First variation of normalized polar capacity, with a
uniform quadratic remainder for bounded Lipschitz perturbations. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Polar

variable {Θ : Type*} [PseudoMetricSpace Θ] [MeasurableSpace Θ]
    [BorelSpace Θ] [CompactSpace Θ] (ν : Measure Θ) [IsProbabilityMeasure ν]
    {f : Θ → ℝ} {B K δ : ℝ} {n : ℕ}

def perturb (n : ℕ) (δ : ℝ) (f : Θ → ℝ) := fun θ => (1+δ*f θ)^n

def remainder (n : ℕ) (B K : ℝ) :=
  3^n*B^2 + 2^n*(3^n*K/((n:ℝ)*(1/2)^n))^2

omit [CompactSpace Θ] [BorelSpace Θ] [MeasurableSpace Θ] in
lemma perturb_lip (n : ℕ) (h : |δ| * B ≤ 1/2) (b : ∀ θ, |f θ| ≤ B)
    (w : ∀ θ φ, |f θ-f φ| ≤ K * dist θ φ) (θ φ : Θ) :
    |perturb n δ f θ-perturb n δ f φ| ≤ 3^n*|δ| * K * dist θ φ := by
  apply (power_diff n (perturb_bounds h (b θ)).2.1 (perturb_bounds h (b φ)).2.1).trans
  rw [add_sub_add_left_eq_sub,←mul_sub,abs_mul]
  have H := mul_le_mul_of_nonneg_left (w θ φ) (abs_nonneg δ)
  exact (mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (3:ℝ)^n)).trans (by ring_nf;exact le_rfl)

omit [PseudoMetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ] [MeasurableSpace Θ] in
lemma perturb_error (n : ℕ) (h : |δ| * B ≤ 1/2) (b : ∀ θ, |f θ| ≤ B) (θ : Θ) :
    |perturb n δ f θ - (1+n*δ*f θ)| ≤ 3^n*B^2*δ^2 := by
  unfold perturb
  rw [mul_assoc (n:ℝ)]
  apply (power_linear n (perturb_bounds h (b θ)).2.2).trans
  have K : f θ ^2 ≤ B^2 := by
    rw [←sq_abs (f θ)]
    exact pow_le_pow_left₀ (abs_nonneg _) (b θ) _
  rw [mul_pow,mul_comm (δ^2),←mul_assoc]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left K (by positivity)) (sq_nonneg _)

omit [PseudoMetricSpace Θ] [CompactSpace Θ] [BorelSpace Θ] in
lemma mean_perturb (n : ℕ) (h : |δ| * B ≤ 1/2) (b : ∀ θ, |f θ| ≤ B)
    (m : Integrable f ν) (k : Integrable (perturb n δ f) ν) :
    |(∫ θ, perturb n δ f θ ∂ν) - (1+n*δ*∫ θ, f θ ∂ν)| ≤ 3^n*B^2*δ^2 := by
  let G := fun θ => 1+n*δ*f θ
  have I : Integrable G ν := (integrable_const _).add (m.const_mul _)
  have E : (∫ θ, G θ ∂ν) = 1+n*δ*∫ θ, f θ ∂ν := by
    unfold G
    rw [integral_add (integrable_const _) (m.const_mul _),integral_const_mul,
      integral_const,probReal_univ,one_smul]
  rw [←E,←integral_sub k I,←Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le_const (C := 3^n*B^2*δ^2)
    (Eventually.of_forall fun θ => by
      rw [Real.norm_eq_abs]
      exact perturb_error n h b θ)).trans
  rw [probReal_univ,mul_one]

theorem first_variation (p : 0 < n) (h : |δ| * B ≤ 1/2)
    (b : ∀ θ, |f θ| ≤ B) (k : 0 ≤ K) (c : Continuous f)
    (w : ∀ θ φ, |f θ-f φ| ≤ K * dist θ φ) :
    |capacity ν n (perturb n δ f) - (1+n*δ*∫ θ, f θ ∂ν)| ≤ remainder n B K * δ^2 := by
  have H : Continuous (perturb n δ f) :=
    (continuous_const.add (continuous_const.mul c)).pow n
  have I : Integrable f ν :=
    integrableOn_univ.mp (c.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have J : Integrable (perturb n δ f) ν :=
    integrableOn_univ.mp (H.continuousOn.integrableOn_compact' isCompact_univ MeasurableSet.univ)
  have R : ∀ θ, (1/2:ℝ)^n ≤ perturb n δ f θ :=
    fun θ => pow_le_pow_left₀ (by norm_num) (perturb_bounds h (b θ)).1 n
  have D : (∫ θ, perturb n δ f θ ∂ν) ≤ 2^n := by
    have V : ∀ θ, perturb n δ f θ ≤ 2^n := fun θ => (le_abs_self _).trans (by
      unfold perturb
      rw [abs_pow]
      exact pow_le_pow_left₀ (abs_nonneg _) (perturb_bounds h (b θ)).2.1 _)
    simpa using integral_mono J (integrable_const ((2:ℝ)^n)) V
  have U := capacity_bounds (show (0:ℝ) < n by positivity)
    (show (0:ℝ) < (1/2)^n by positivity) (show 0 ≤ 3^n*|δ| * K by positivity)
    R H J (perturb_lip n h b w)
  let a := (3^n*K/((n:ℝ)*(1/2)^n))^2
  have E : (3^n*|δ| * K/((n:ℝ)*(1/2)^n))^2 = a*δ^2 := by
    unfold a
    rw [div_pow,mul_pow,mul_pow,sq_abs]
    ring
  rw [E,mul_add,mul_one] at U
  have Q := mul_le_mul_of_nonneg_right D (show 0 ≤ a*δ^2 by unfold a;positivity)
  have M := abs_le.mp (mean_perturb ν n h b I J)
  change _ ≤ (3^n*B^2+2^n*a)*δ^2
  have W : 0 ≤ 2^n*a*δ^2 := by unfold a;positivity
  exact abs_le.mpr ⟨by linarith [M.1,U.1],by linarith [M.2,U.2]⟩

end Polar
end KiwiLean.S0003
