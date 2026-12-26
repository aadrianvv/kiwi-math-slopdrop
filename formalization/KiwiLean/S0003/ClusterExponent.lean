import KiwiLean.S0003.ClusterCapacity
import KiwiLean.S0003.FiniteTests

/-! Single-group impact on the exponent, relative to a ball
of the corrected detection radius. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real MeasureTheory
open scoped Topology
namespace Polar
open Arrangement

def baseCost (d : ℕ) (u ζ : ℝ) := (1-ζ/u)^(d-2)*u

def offsetError (d : ℕ) (B : ℝ) := clusterError d B + 3^(d-2)*B^2

variable {d : ℕ} (A : Chart d) (Y : Finset (Coord d))
    {B u ζ : ℝ} (hd : 3 ≤ d) (p : 0 < u) (g : 4*B ≤ u) (z : 0 ≤ ζ) (a : ζ ≤ B)

include hd p g z a

lemma base_error :
    |baseCost d u ζ - (u - betaRate d * ζ)| ≤ 3^(d-2)*B^2/u := by
  have H : |-(ζ/u)| ≤ 1 := by rw [abs_neg,abs_of_nonneg (by positivity),div_le_one p];linarith
  have K := mul_le_mul_of_nonneg_right (power_linear (d-2) H) p.le
  have E : ((d-2:ℕ):ℝ) = betaRate d := by rw [betaRate,Nat.cast_sub (by omega)];norm_num
  rw [E,←sub_eq_add_neg,←abs_of_pos p,←abs_mul,abs_of_pos p] at K
  have R : |baseCost d u ζ - (u - betaRate d * ζ)| ≤ 3^(d-2)*ζ^2/u := by
    convert K using 1
    · congr 1
      unfold baseCost
      rw [sub_mul]
      field_simp
      ring
    field_simp
  exact R.trans (div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ z a 2) (by positivity)) p.le)

theorem exponent_error (b : ∀ x ∈ cluster Y, ‖embed (A x)‖ ≤ B) :
    |u * clusterCapacity A Y u ζ - baseCost d u ζ - betaRate d * supportMean A Y| ≤
      offsetError d B / u := by
  have H := abs_le.mp (base_error hd p g z a)
  have K := abs_le.mp (cluster_variation A Y hd p g z a b)
  rw [offsetError,add_div]
  exact abs_le.mpr ⟨by linarith [H.2,K.1],by linarith [H.1,K.2]⟩

omit hd p g z a in
lemma support_nonneg : 0 ≤ supportMean A Y :=
  integral_nonneg (fun _ => (endpoints _ _).2)

omit p g z a in
lemma exponent_nonneg : 0 ≤ betaRate d * supportMean A Y :=
  mul_nonneg (betaRate_pos hd).le (support_nonneg _ _)

end Polar
end KiwiLean.S0003
