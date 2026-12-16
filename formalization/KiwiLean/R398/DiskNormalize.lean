import KiwiLean.R398.ArmNormalize

/-!
# The same lattice prefactor for the literal Euclidean one-arm event

The inner and outer digital disks differ from the requested scale by
one lattice step; their conformal radii differ by at most two units.
This additive perturbation costs a relative error of order 1/r.
-/

namespace KiwiLean.R398.Arm

open KiwiLean.R404.Triangular Filter Real Set
open scoped Topology
noncomputable section

private theorem root_ratio {x : ℝ} (xp : 0 < x) :
    |x ^ armExponent - 1| ≤ |x-1| := by
  have ap : 0 ≤ armExponent := by norm_num [armExponent]
  have hi : armExponent ≤ 1 := by norm_num [armExponent]
  rcases le_total x 1 with h|h
  · have le := rpow_le_one xp.le h ap
    rw [abs_of_nonpos (sub_nonpos.mpr le),abs_of_nonpos (sub_nonpos.mpr h)]
    have b := rpow_le_rpow_of_exponent_ge xp h hi
    rw [rpow_one] at b
    linarith
  · have le := one_le_rpow h ap
    rw [abs_of_nonneg (sub_nonneg.mpr le),abs_of_nonneg (sub_nonneg.mpr h)]
    have b := rpow_le_rpow_of_exponent_le h hi
    rw [rpow_one] at b
    linarith

theorem shift_scale {r R K c η p : ℝ} (high : 4 ≤ r) (diff : |r-R| ≤ 2)
    (kp : 0 < K) (cp : 0 < c) (ep : 0 < η)
    (h : |R ^ armExponent * p - c| ≤ K * R ^ (-η)) :
    |r ^ armExponent * p - c| ≤ (2*K*(1/2:ℝ)^(-η)+4*c)*r^(-(min η 1)) := by
  have rp : 0 < r := by linarith
  have rr : r/2 ≤ R := by linarith [(abs_le.mp diff).2]
  have rp' : 0 < R := by linarith
  let z := (r/R)^armExponent
  have zp : 0 < z := by unfold z; positivity
  have zd : |z-1| ≤ 4/r := by
    refine (root_ratio (div_pos rp rp')).trans ?_
    rw [div_sub_one rp'.ne',abs_div,abs_of_pos rp']
    exact (div_le_div_iff₀ rp' rp).mpr (by
      linarith [mul_le_mul_of_nonneg_right diff rp.le])
  have zu : z ≤ 2 := by
    have le : 4/r ≤ 1 := (div_le_one rp).mpr high
    linarith [(abs_le.mp (zd.trans le)).2]
  have eq : r^armExponent*p-c = z*(R^armExponent*p-c)+(z-1)*c := by
    have rpow := rpow_pos_of_pos rp' armExponent
    unfold z
    rw [div_rpow rp.le rp'.le]
    field_simp
    ring
  have bound : |r^armExponent*p-c| ≤ 2*(K*R^(-η))+(4/r)*c := by
    rw [eq]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_pos zp,abs_of_pos cp]
    exact add_le_add (mul_le_mul zu h (abs_nonneg _) (by norm_num))
      (mul_le_mul_of_nonneg_right zd cp.le)
  have one : 1 ≤ r := by linarith
  have decay := rpow_le_rpow_of_exponent_le one (neg_le_neg (min_le_left η 1))
  have inv := rpow_le_rpow_of_exponent_le one (neg_le_neg (min_le_right η 1))
  rw [rpow_neg_one] at inv
  have main := (lower_scale ep rp rr).trans
    (mul_le_mul_of_nonneg_left decay (by positivity))
  apply bound.trans
  rw [show 4/r = 4*r⁻¹ by ring]
  linarith only [mul_le_mul_of_nonneg_left main kp.le,mul_le_mul_of_nonneg_right inv cp.le]

theorem UniformPrefactor.disk {c η : ℝ} (h : UniformPrefactor c η)
    (cp : 0 < c) (ep : 0 < η) : DiskPrefactor c (min η 1) := by
  obtain ⟨K,R₀,kp,uniform⟩ := h
  refine ⟨2*K*(1/2:ℝ)^(-η)+4*c,by positivity,?_⟩
  filter_upwards [eventually_ge_atTop (4:ℝ),eventually_ge_atTop (R₀+2)] with r hi big
  have near (s : ℝ) (low : r-1 ≤ s) (high : s ≤ r+1) :
      |r^armExponent * armProb (Arm.disk s) - c| ≤ (2*K*(1/2:ℝ)^(-η)+4*c)*r^(-(min η 1)) := by
    have sp : 1 < s := by linarith
    have d := disk_domain (zero_lt_one.trans sp).le
    obtain ⟨l,u⟩ := radius_disk sp
    have h := uniform _ d (by linarith)
    exact shift_scale hi (abs_le.mpr ⟨by linarith,by linarith⟩) kp cp ep h
  have nn := rpow_nonneg (by linarith : 0 ≤ r) armExponent
  apply abs_le.mpr
  constructor
  · linarith only [(abs_le.mp (near (r+1) (by linarith) le_rfl)).1,
      mul_le_mul_of_nonneg_left (disk_lower (r := r)) nn]
  · linarith only [(abs_le.mp (near (r-1) le_rfl (by linarith))).2,
      mul_le_mul_of_nonneg_left (disk_upper (by linarith : 1 ≤ r)) nn]

theorem DiskPrefactor.limit {c η : ℝ} (h : DiskPrefactor c η) (ep : 0 < η) :
    Tendsto (fun r : ℝ => r ^ armExponent * diskProb r) atTop (𝓝 c) := by
  obtain ⟨K,_,est⟩ := h
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (g := fun r : ℝ => K*r^(-η)) (Eventually.of_forall fun _ => norm_nonneg _) ?_ ?_
  · simpa only [Real.norm_eq_abs] using est
  · simpa only [mul_zero] using (tendsto_rpow_neg_atTop ep).const_mul K

/-- Power comparison on comparable domains determines the absolute critical
site normalization in the equilateral embedding. -/
theorem absolute_of_ratio {η : ℝ} (ep : 0 < η) (ratio : RatioPower η) :
    ∃ c : ℝ, 0 < c ∧ UniformPrefactor c η ∧ DiskPrefactor c (min η 1) ∧
      Tendsto (fun r : ℝ => r ^ armExponent * diskProb r) atTop (𝓝 c) := by
  obtain ⟨c,cp,h⟩ := uniform_of_ratio ep ratio
  have d := h.disk cp ep
  exact ⟨c,cp,h,d,d.limit (lt_min ep zero_lt_one)⟩

end
end KiwiLean.R398.Arm
