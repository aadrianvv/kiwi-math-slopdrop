import KiwiLean.R007.SideGaussianTails
import KiwiLean.R007.SideModeLocation
/-! An explicitly chosen tilt makes the prescribed Durfee side the
literal mode and gives a polynomial lower probability for that side.
This is used to get exact-size mass from the actual wing lattice law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Switch
open MeasureTheory ProbabilityTheory Finset

def modeScale (d:ℕ):ℝ:=(d:ℝ)/Real.log 2
theorem modeScale_pos {d:ℕ} (h:0<d):0<modeScale d:=
  div_pos (by exact_mod_cast h) (Real.log_pos (by norm_num))
def modeTilt (d:ℕ) (h:0<d):Tilt:=expTilt (modeScale d) (modeScale_pos h)
theorem modeTilt_half (d:ℕ) (h:0<d):((modeTilt d h:ℝ)^d)=1/2 := by
  have P:(d:ℝ)≠0:=by exact_mod_cast h.ne'
  have H:Real.log 2≠0:=(Real.log_pos (by norm_num:1<(2:ℝ))).ne'
  rw [modeTilt,expTilt_pow,show -(d:ℝ)/modeScale d= -(Real.log 2) by
    unfold modeScale;field_simp,Real.exp_neg,Real.exp_log (by norm_num:0<(2:ℝ)),one_div]
theorem mode_exact (q:Tilt) (d:ℕ) (Q:(q:ℝ)^d=1/2):sideMode q=d := by
  by_contra ne
  rcases Nat.lt_or_gt_of_ne ne with A|B
  · have H:(1/2:ℝ)≤(q:ℝ)^(sideMode q+1):=Q ▸
        pow_le_pow_of_le_one q.property.1.le q.property.2.le (show sideMode q+1≤d by omega)
    exact (not_lt_of_ge (mode_ratio q)) (ratio_high_before_half q _ H)
  · exact (not_lt_of_ge (ratio_low_after_half q d Q.le)) (before_mode q B)

theorem weight_le_mode (q:Tilt) (k:ℕ):sideWeight q k≤sideWeight q (sideMode q) := by
  let m:=sideMode q
  have bound (j:ℕ):sideWeight q m*(q:ℝ)^(j*(j-1))≤sideWeight q m:=
    mul_le_of_le_one_right (sideWeight_pos q _).le (pow_le_one₀ q.property.1.le q.property.2.le)
  by_cases h:k≤m
  · have L:=lower_side_envelope q (m-k) (Nat.sub_le _ _)
    change sideWeight q (m-(m-k))≤_ at L
    rw [Nat.sub_sub_self h] at L
    exact L.trans (bound _)
  · have U:=upper_side_envelope q (k-m)
    change sideWeight q (m+(k-m))≤_ at U
    rw [Nat.add_sub_of_le (by omega:m≤k)] at U
    exact U.trans (bound _)

theorem half_mode_norm (q:Tilt) (d:ℕ) (Q:(q:ℝ)^d=1/2):
    normalizer q≤((2*d+1:ℕ):ℝ)*sideWeight q d+2*sideWeight q d := by
  have m:=mode_exact q d Q
  have tail (j:ℕ):sideWeight q (j+(2*d+1))≤(1/2:ℝ)^j*sideWeight q d := by
    let l:=j+d+1
    have H:=upper_side_envelope q l
    rw [m,show d+l=j+(2*d+1) by dsimp [l];omega] at H
    have E:d*j≤l*(l-1):=by
      have A:d≤l:=by dsimp [l];omega
      have B:j≤l-1:=by dsimp [l];omega
      exact Nat.mul_le_mul A B
    have P: (q:ℝ)^(l*(l-1))≤(1/2:ℝ)^j:=by
      rw [←Q,←pow_mul]
      exact pow_le_pow_of_le_one q.property.1.le q.property.2.le E
    exact H.trans ((mul_le_mul_of_nonneg_left P (sideWeight_pos q d).le).trans_eq (mul_comm _ _))
  have p:Summable (fun j:ℕ=>(1/2:ℝ)^j):=summable_geometric_of_norm_lt_one (by norm_num)
  have S:=((summable_nat_add_iff (2*d+1)).mpr (sideWeight_summable q)).tsum_le_tsum tail (p.mul_right _)
  have V:∑'j:ℕ,(1/2:ℝ)^j=2:=by rw [tsum_geometric_of_norm_lt_one (by norm_num)];norm_num
  rw [tsum_mul_right,V] at S
  unfold normalizer
  rw [←(sideWeight_summable q).sum_add_tsum_nat_add (2*d+1)]
  apply add_le_add _ S
  calc _≤∑_j∈range (2*d+1),sideWeight q d:=sum_le_sum fun i _=>m ▸ weight_le_mode q i
       _=_:=by simp

/-- Only polynomial mass is needed, not a local limit for the side. -/
theorem prescribed_side_mass (d:ℕ) (hd:0<d):
    1/(2*(d:ℝ)+3)≤(sideLaw (modeTilt d hd)).real {d} := by
  let q:=modeTilt d hd
  rw [sideLaw_atom]
  apply (div_le_div_iff₀ (by positivity) (normalizer_pos _)).mpr
  have H:=half_mode_norm q d (modeTilt_half d hd)
  push_cast at H
  nlinarith only [H]

#print axioms mode_exact
#print axioms prescribed_side_mass
end KiwiLean.R007.Switch
