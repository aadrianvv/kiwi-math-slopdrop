import KiwiLean.R007.ExactTemperatureTransfer
import KiwiLean.R007.SideDeficit
import Mathlib.NumberTheory.Harmonic.Bounds

/-! No per-coordinate hypothesis remains in the thermal robustness bound:
for d and M comparable, the entire slope-variance bill is only
O(|a−1| M log(d+1)) and either insertion normalization is Θ(d). -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier.Temperature
open Real Finset Filter MeasureTheory ProbabilityTheory KiwiLean.R007.Switch
open scoped ENNReal NNReal Classical

theorem harmonic_letters (d:ℕ) :
    (∑i:Fin d,((i.val:ℝ)+1)⁻¹)≤1+log d:=by
  have E:(∑i:Fin d,((i.val:ℝ)+1)⁻¹)=(harmonic d:ℝ):=by
    simp [harmonic,Rat.cast_sum,Rat.cast_inv]
    exact Fin.sum_univ_eq_sum_range (fun i:ℕ=>((i:ℝ)+1)⁻¹) d

  rw [E];exact harmonic_le_one_add_log d

theorem total_thermal_variance (d:ℕ){M:ℝ}(p:0<M)(a b:ℝ) :
    (∑i:Fin d,4*rvar a (((i.val:ℝ)+1)/M) b)≤8*(exp b+1)*|a-1| *M*(1+log d) := by
  let c:=8*(exp b+1)*|a-1| *M
  have H (i:Fin d):4*rvar a (((i.val:ℝ)+1)/M) b≤c*((i.val:ℝ)+1)⁻¹:=by
    apply (mul_le_mul_of_nonneg_left (min_le_right 4 _) (by norm_num:0≤(4:ℝ))).trans_eq
    dsimp[c];rw[div_div_eq_mul_div];ring
  apply (sum_le_sum (fun i _=>H i)).trans
  rw [←mul_sum]
  exact mul_le_mul_of_nonneg_left (harmonic_letters d) (by dsimp[c]; positivity)

theorem thermal_center {d:ℕ} {M b:ℝ} (p:0<M) (hd:(d:ℝ)/M≤b) :
    (d:ℝ)*exp (-b)/2 ≤ center (boltzTilt M p) (lateSites d) :=by
  let q:=boltzTilt M p
  have single (i:Fin d):exp (-b)≤(q:ℝ)^(i.val+1):=by
    change exp (-b)≤exp (-1/M)^_
    rw [←Real.exp_nat_mul,Real.exp_le_exp]
    push_cast
    have I:((i.val:ℝ)+1)/M≤b:=(div_le_div_of_nonneg_right (by exact_mod_cast i.isLt : (i.val:ℝ)+1≤d) p.le).trans hd
    nlinarith only [I,show ((i.val:ℝ)+1)*(-1/M) = -(((i.val:ℝ)+1)/M) by ring]
  have B:(∑_i∈lateSites d,exp (-b))≤center q (lateSites d):=sum_le_sum fun i _=>single i
  simp only [sum_const,nsmul_eq_mul] at B
  have L:(d:ℝ)≤2*((lateSites d).card:ℝ):=by exact_mod_cast late_half d
  linarith only [B,mul_le_mul_of_nonneg_right L (exp_pos (-b)).le]

theorem uniform_dose {a M b:ℝ} (mp:0<M) (d:ℕ) (u t:ℝ) :
    dose d a M b t u ≤2*(d+1)*exp (-t*u+t^2*(8*(exp b+1)*|a-1| *M*(1+log d))) :=by
  unfold dose;gcongr; exact total_thermal_variance d mp a b

#print axioms total_thermal_variance
#print axioms thermal_center
end KiwiLean.R007.BlockFourier.Temperature

