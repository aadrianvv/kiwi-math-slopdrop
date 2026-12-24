import KiwiLean.R404.LatticeInversion
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral

/-! FISHER (8): the exponential shell-characteristic envelope yields sharp
lattice difference estimates at every fixed order. The envelope is an
explicit input; it is the manuscript's reservoir conclusion, not an
external theorem. -/

noncomputable section

open MeasureTheory Set Filter Complex
open scoped Real Topology

namespace KiwiLean.R404

/-- FISHER (3), with a free mass prefactor A. For the manuscript take
A = C r^(-a). This is an assumption on the actual unnormalized transform. -/
def ShellFourierEnvelope (p : ℕ → ℝ) (A c r d : ℝ) : Prop :=
  ∀ θ ∈ Icc (-π) π, ‖shellCharacteristic p θ‖ ≤
    A * Real.exp (-(c * r) * |θ| ^ (1 / d))

/-- The order-dependent constant from substitution into the Gamma integral. -/
def fourierConstant (d c : ℝ) (j : ℕ) : ℝ :=
  c ^ (-d * (j+1 : ℕ)) * d * Real.Gamma (d * (j+1 : ℕ)) / π

theorem fourierConstant_pos {d c : ℝ} (hd : 0 < d) (hc : 0 < c) (j : ℕ) :
    0 < fourierConstant d c j := by
  unfold fourierConstant
  exact div_pos (mul_pos (mul_pos (Real.rpow_pos_of_pos hc _) hd)
    (Real.Gamma_pos_of_pos (by positivity))) Real.pi_pos

private theorem abs_integrable_of_pos {f : ℝ → ℝ} (hf : IntegrableOn f (Ioi 0)) :
    Integrable (fun x => f |x|) := by
  have hp : IntegrableOn (fun x => f |x|) (Ioi 0) :=
    hf.congr_fun (fun x hx => by rw [abs_of_pos (mem_Ioi.mp hx)]) measurableSet_Ioi
  have hn : IntegrableOn (fun x => f |x|) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    let e : MeasurableEmbedding fun x : ℝ => -x :=
      (Homeomorph.neg ℝ).isClosedEmbedding.measurableEmbedding
    rw [e.integrableOn_map_iff]
    simp_rw [Function.comp_def, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi hp
  have hall := hn.union hp
  rwa [Iic_union_Ioi, IntegrableOn, Measure.restrict_univ] at hall

/-- FISHER (8), and the terminal-shell estimate in PROOF §5 (no tail cutoff).
The normalization is precisely one power of M = r^d for inversion and
one additional power per forward difference. -/
theorem diff_le_of_shellFourier {p : ℕ → ℝ} {A c r d : ℝ}
    (hp : Summable (fun n => |p n|)) (hA : 0 ≤ A) (hc : 0 < c) (hr : 0 < r)
    (hd : 0 < d) (env : ShellFourierEnvelope p A c r d) (j n : ℕ) :
    |diff j p n| ≤ fourierConstant d c j * A / (r ^ d) ^ (j+1) := by
  let G (x : ℝ) := x ^ j * Real.exp (-(c * r) * x ^ (1 / d))
  have hpos : IntegrableOn G (Ioi 0) := by
    simpa only [Real.rpow_natCast] using
      (integrableOn_rpow_mul_exp_neg_mul_rpow (p := 1 / d) (s := (j : ℝ))
        (b := c * r) (by linarith [Nat.cast_nonneg (α := ℝ) j])
        (one_div_pos.mpr hd) (mul_pos hc hr))
  have hG := (abs_integrable_of_pos hpos).const_mul A
  have hpi : 0 < 2 * π := by positivity
  have hθ : ∀ᵐ θ ∂angleMeasure, θ ∈ Ioc (-π) π :=
    ae_restrict_mem measurableSet_Ioc
  have hb : ∀ᵐ θ ∂angleMeasure,
      ‖diffMultiplier θ ^ j * shellCharacteristic p θ * latticePhase (-θ) n‖ ≤ A * G |θ| := by
    filter_upwards [hθ] with θ hθ'
    simp only [norm_mul, norm_pow, norm_latticePhase, mul_one]
    exact (mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) (norm_diffMultiplier_le θ) j)
      (env θ (Ioc_subset_Icc_self hθ')) (norm_nonneg _) (by positivity)).trans_eq (by unfold G; ring)
  have he : (∫ x in Ioi (0 : ℝ), G x) =
      (c * r) ^ (-d * (j+1 : ℕ)) * d * Real.Gamma (d * (j+1 : ℕ)) := by
    have e := integral_rpow_mul_exp_neg_mul_rpow (p := 1 / d) (q := (j : ℝ)) (b := c * r)
      (one_div_pos.mpr hd) (by linarith [Nat.cast_nonneg (α := ℝ) j]) (mul_pos hc hr)
    have hβ : (j : ℝ) + 1 = ((j + 1 : ℕ) : ℝ) := by norm_cast
    rw [hβ, div_div_eq_mul_div, div_one, div_div_eq_mul_div, div_one, div_div_eq_mul_div,
      one_mul, div_one, show -(↑(j + 1) : ℝ) * d = -d * ↑(j + 1) by ring,
      mul_comm (↑(j + 1) : ℝ) d] at e
    simpa only [Real.rpow_natCast] using e
  rw [← Real.norm_eq_abs, ← Complex.norm_real, lattice_diff_inversion hp, norm_div,
    Complex.norm_real, Real.norm_of_nonneg hpi.le]
  calc
    _ ≤ (∫ θ, A * G |θ| ∂angleMeasure) / (2 * π) :=
      div_le_div_of_nonneg_right (norm_integral_le_of_norm_le hG.integrableOn hb) hpi.le
    _ ≤ (∫ θ, A * G |θ|) / (2 * π) :=
      div_le_div_of_nonneg_right
        (setIntegral_le_integral hG (Eventually.of_forall fun θ => by unfold G; positivity)) hpi.le
    _ = _ := by
      rw [integral_const_mul, integral_comp_abs, he, Real.mul_rpow hc.le hr.le]
      have hpow : r ^ (-d * (j+1 : ℕ)) = ((r ^ d) ^ (j+1))⁻¹ := by
        rw [show -d * (j+1 : ℕ) = -(d * (j+1 : ℕ)) by ring, Real.rpow_neg hr.le,
          ← Real.rpow_natCast (r ^ d), ← Real.rpow_mul hr.le]
      rw [hpow]
      unfold fourierConstant
      field_simp [Real.pi_ne_zero, show (r ^ d) ^ (j+1) ≠ 0 by positivity]
  
#print axioms diff_le_of_shellFourier

end KiwiLean.R404
