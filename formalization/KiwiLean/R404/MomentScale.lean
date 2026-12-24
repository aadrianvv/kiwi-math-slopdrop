import KiwiLean.R404.MomentDiagonal
import KiwiLean.R404.CutoffLaplaceTests

/-! # The 3/4 normalization and the vanishing diagonal -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal
open scoped ENNReal NNReal Topology Classical

open Real

theorem capacity_trim {r D : ℕ} (rp : 1 ≤ r) {η : ℝ} (ep : 0 < η) (e1 : η ≤ 1)
    (small : (r:ℝ) ≤ η * D) (t : ℕ) :
    capacity t r ≤ 9 * η^(3/4:ℝ) * capacity t D := by
  have one : (1:ℝ) ≤ r := by exact_mod_cast rp
  have dim : 2*(r:ℝ)+1 ≤ 3*η*(2*D+1) := by
    linarith only [one,small,ep,Nat.cast_nonneg (α:=ℝ) r]
  have sq : (2*(r:ℝ)+1)^2 ≤ 9*η^(3/4:ℝ)*(2*D+1)^2 := by
    apply (pow_le_pow_left₀ (by positivity) dim 2).trans
    have order : η^2 ≤ η^(3/4:ℝ) := by
      rw [← rpow_two]
      exact rpow_le_rpow_of_exponent_ge ep e1 (by norm_num)
    rw [mul_pow,mul_pow,show (3:ℝ)^2 = 9 by norm_num]
    gcongr
  have radial' : (r:ℝ)^(3/4:ℝ) ≤ η^(3/4:ℝ)*(D:ℝ)^(3/4:ℝ) := by
    rw [← mul_rpow ep.le (Nat.cast_nonneg _)]
    exact rpow_le_rpow (by positivity) small (by norm_num)
  have := radial_pos
  unfold capacity
  rw [mul_add (9*_),← mul_assoc]
  refine add_le_add (mul_le_mul_of_nonneg_right sq (by positivity)) ?_
  apply (mul_le_mul_of_nonneg_left radial' (by positivity)).trans
  nlinarith only [show 0 ≤ (radial+9)*η^(3/4:ℝ)*(D:ℝ)^(3/4:ℝ) by positivity]

def factorBudget (e H : ℝ) :=
  2*((2*H+1)^2 * (e/2)^(-(5/4:ℝ)) + 4*(radial+9) * H^(3/4:ℝ))

theorem factorBudget_pos {e H : ℝ} (ep : 0 < e) (hp : 0 < H) : 0 < factorBudget e H := by
  have := radial_pos
  unfold factorBudget
  positivity

theorem capacity_price {R e H : ℝ} (one : 1 ≤ R) (ep : 0 < e) (low : 2 ≤ e*R)
    {D : ℕ} (size : (D:ℝ) ≤ H*R) (hp : 0 < H) :
    factor R * capacity (microRadius e R) D ≤ factorBudget e H := by
  have rp := zero_lt_one.trans_le one
  have big : e/2 * R ≤ (microRadius e R:ℝ) := by
    have le : (↑⌊e*R⌋₊:ℝ) ≤ (microRadius e R:ℝ) := Nat.cast_le.mpr (le_max_right _ _)
    linarith only [Nat.lt_floor_add_one (e*R),le,low]
  have p := radial_pos
  have dim : 2*(D:ℝ)+1 ≤ (2*H+1)*R := by linarith
  have rad := rpow_le_rpow_of_nonpos (by positivity) big (by norm_num : -(5/4:ℝ) ≤ 0)
  calc
    _ ≤ factor R * (((2*H+1)*R)^2*(e/2*R)^(-(5/4:ℝ)) +
        4*(radial+9)*(H*R)^(3/4:ℝ)) := by
      unfold factor capacity
      gcongr
    _ = _ := by
      have prod : R^2 * R^(-(5/4:ℝ)) = R^(3/4:ℝ) := by
        rw [← rpow_two,← rpow_add rp,show (2+ -(5/4):ℝ)=3/4 by norm_num]
      have cancel : R^(-(3/4:ℝ)) * R^(3/4:ℝ) = 1 := by rw [← rpow_add rp,neg_add_cancel,rpow_zero]
      rw [factor,mul_pow,mul_rpow (by positivity : 0 ≤ e/2) rp.le,mul_rpow hp.le rp.le]
      calc
        _ = 2*((2*H+1)^2*(e/2)^(-(5/4:ℝ)) *
            (R^(-(3/4:ℝ))*(R^2 * R^(-(5/4:ℝ)))) +
            4*(radial+9)*H^(3/4:ℝ)*(R^(-(3/4:ℝ))*R^(3/4:ℝ))) := by ring
        _ = _ := by rw [prod,cancel,mul_one,mul_one];rfl

theorem scale_bound {K : ℝ} (k1 : 1 ≤ K) (fr : FrozenOrder K)
    {R e H : ℝ} (one : 1 ≤ R) (ep : 0 < e) (low : 2 ≤ e*R) (hp : 0 < H)
    {D : ℕ} (dp : 1 ≤ D) (size : (D:ℝ) ≤ H*R)
    {W : Finset Site} {z : Site} (sub : ∀ i ∈ W, latticeDist z i ≤ D)
    {p : Finset Site → ℝ} (h : majorant (microRadius e R) p) (k : ℕ) :
    (factor R)^k * expand W p k ∅ ≤
      (budget K * factorBudget e H)^k * (k.factorial:ℝ) := by
  have fp : 0 < factor R := by have := zero_lt_one.trans_le one;unfold factor;positivity
  have bp := zero_le_one.trans (budget_one k1)
  have bd := factorial_bound k1 fr (le_max_left _ _) h dp sub k
  apply (mul_le_mul_of_nonneg_left bd (pow_nonneg fp.le k)).trans
  rw [← mul_assoc,← mul_pow,mul_left_comm (factor R)]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀
    (mul_nonneg bp (mul_nonneg fp.le (capacity_nn ..)))
    (mul_le_mul_of_nonneg_left (capacity_price one ep low size hp) bp) k) (Nat.cast_nonneg _)

#print axioms scale_bound
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
