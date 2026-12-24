import KiwiLean.R398.MesoscopicError

/-!
# Uniform smoothing on the common scale: (14) implies (15)

Take γ no larger than c/4 and 1/2. For every domain of radius r
in [R/3,3R], the same scale ℓ = R^(1-γ) works. After multiplication
by (r/ℓ)^a, the two errors are O(R^(2γ-c)) and O(R^(-γ/2)).
-/

namespace KiwiLean.R398.Arm.Transform

open KiwiLean.R404.Triangular Set Filter Real
open scoped Topology
noncomputable section

theorem scale_bounds {γ c R r : ℝ} (gp : 0 < γ) (slack : 4*γ ≤ c)
    (rp : 1 ≤ R) (large : 3 ≤ R^γ) (lo : R/3 ≤ r) (hi : r ≤ 3*R) :
    meso γ R ≤ r ∧
    (r/meso γ R)^2 * r^(-c) ≤ 9 * (1/3:ℝ)^(-c) * R^(-(γ/2)) ∧
    (r/meso γ R)^(-(1/2:ℝ)) ≤ (1/3:ℝ)^(-(1/2:ℝ)) * R^(-(γ/2)) := by
  have pos := zero_lt_one.trans_le rp
  have m : 0 < meso γ R := by unfold meso;positivity
  have base : R / meso γ R = R^γ := by
    unfold meso
    rw [rpow_sub pos, rpow_one]
    field_simp
  have lower : (1/3:ℝ)*R^γ ≤ r / meso γ R := by
    rw [← base,← mul_div_assoc]
    exact div_le_div_of_nonneg_right (by linarith) m.le
  have upper : r / meso γ R ≤ 3*R^γ := by
    rw [← base,← mul_div_assoc]
    exact div_le_div_of_nonneg_right hi m.le
  refine ⟨(one_le_div m).mp (by linarith),?_,?_⟩
  · have rough : r^(-c) ≤ (1/3:ℝ)^(-c)*R^(-c) := by
      rw [← mul_rpow (by norm_num : (0:ℝ) ≤ 1/3) pos.le]
      exact rpow_le_rpow_of_nonpos (by positivity) (by linarith) (by linarith)
    have yu := (one_le_div m).mp (by linarith : 1 ≤ r / meso γ R)
    have ps := m.trans_le yu
    have est := mul_le_mul (pow_le_pow_left₀ (div_pos ps m).le upper 2) rough
      (rpow_nonneg ps.le _) (sq_nonneg _)
    refine est.trans ?_
    have ee : (R^γ)^2 * R^(-c) ≤ R^(-(γ/2)) := by
      rw [← rpow_mul_natCast pos.le,← rpow_add pos]
      push_cast
      exact rpow_le_rpow_of_exponent_le rp (by linarith)
    linarith only [mul_le_mul_of_nonneg_left ee
      (by positivity : 0 ≤ 9 * (1/3:ℝ)^(-c))]
  · have cmp := rpow_le_rpow_of_nonpos (by positivity) lower (by norm_num : -(1/2:ℝ) ≤ 0)
    rw [mul_rpow (by norm_num : (0:ℝ) ≤ 1/3) (by positivity),← rpow_mul pos.le,
      show γ * -(1/2:ℝ) = -(γ/2) by ring] at cmp
    exact cmp

theorem tests_of_transform {c : ℝ} (cp : 0 < c) (power : TransformPower c) :
    ∃ (h : ℝ → ℝ) (k γ η K R₀ : ℝ),
      Window h ∧ 0 < k ∧ 0 < γ ∧ γ < 1 ∧ 0 < η ∧ 0 < K ∧
      ∀ (R : ℝ) (U : Set Site), R₀ ≤ R → Domain U → R/3 ≤ radius U → radius U ≤ 3*R →
        |testMass h U (meso γ R) / (k * (meso γ R) ^ armExponent) - 1| ≤ K * R ^ (-η) := by
  obtain ⟨A,S,ap,est⟩ := power
  obtain ⟨B,bp,err⟩ := frequency_error
  let γ := min (c/4) (1/2)
  have gp : 0 < γ := by unfold γ;positivity
  have small : γ < 1 := (min_le_right _ _).trans_lt (by norm_num)
  have slack : 4*γ ≤ c := by unfold γ;linarith [min_le_left (c/4) (1/2)]
  obtain ⟨N,hN⟩ := eventually_atTop.mp
    ((tendsto_rpow_atTop gp).eventually (eventually_ge_atTop (3:ℝ)))
  let K := ((9*(1/3:ℝ)^(-c))*A*cost + B*(1/3:ℝ)^(-(1/2:ℝ))) / lead
  have pos := lead_positive.1
  have nn := cost_nonneg
  have kp : 0 < K := by unfold K;positivity
  refine ⟨window,lead,γ,γ/2,K,max (max N (3*S)) 1,window_valid,pos,gp,small,by positivity,kp,?_⟩
  intro R U large dom lo hi
  obtain ⟨big,rp⟩ := max_le_iff.mp large
  obtain ⟨big,start⟩ := max_le_iff.mp big
  obtain ⟨le,upper,lower⟩ := scale_bounds gp slack rp (hN R big) lo hi
  have p := zero_lt_one.trans_le rp
  have lp : 0 < meso γ R := by unfold meso;positivity
  have ru := lp.trans_le le
  have goal := err dom.1 lp le (est _ dom (by linarith))
  refine (relative_convert lp le bp (by positivity) goal).trans ?_
  unfold K
  rw [div_mul_eq_mul_div]
  apply div_le_div_of_nonneg_right _ pos.le
  linarith only [mul_le_mul_of_nonneg_right upper (mul_nonneg ap.le nn),
    mul_le_mul_of_nonneg_left lower bp.le]

end
end KiwiLean.R398.Arm.Transform
