import KiwiLean.R404.Dec24LiteralNolinOneArm
import KiwiLean.R404.Dec24CriticalBoxArms
/-! Restoring the origin and shifting the outer colored layer changes a published
marker-arm bound by an absolute factor, not by a different critical exponent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem colored_word_upper {p:Set.Icc (0:ℝ) 1}{a B k K:ℝ}{n:ℕ}
    (Bp:0<B)(Kp:0<K)(npos:0<n)
    (crit:∀ m:ℕ,0<m→BoxPowers KiwiLean.R398.Arm.critical k K m)
    (cmp:∀ m:ℕ,2≤m→m≤n+1→
       a*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m) ≤ (siteLaw p).real (oneMarker m) ∧
       (siteLaw p).real (oneMarker m) ≤ B*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m)) :
    (siteLaw p).real (fullPlaneArm 0 n) ≤ max 1 (B*2*K*((1/2:ℝ)^(-armExponent)))*(n:ℝ)^(-armExponent) := by
  let pc:=KiwiLean.R398.Arm.critical
  have E:0<armExponent:=by norm_num [armExponent]
  have np:0<(n:ℝ):=by exact_mod_cast npos
  by_cases ns:n=1
  · subst n
    simp only [Nat.cast_one,Real.one_rpow,mul_one]
    exact (measureReal_le_one (μ:=siteLaw p)).trans (le_max_left _ _)
  have h2:2≤n:=by omega
  let m:=n-1
  have mh:0<m:=by dsimp [m];omega
  have successor:m+1=n:=by dsimp [m];omega
  have center:(1/2:ℝ)*(siteLaw pc).real (oneMarker n)≤(siteLaw pc).real (fullPlaneArm 0 m):=by
    have hh:=origin_factor (p:=pc) m
    rwa [successor] at hh
  have upper:(siteLaw p).real (fullPlaneArm 0 n)≤ B*(2*(K*(m:ℝ)^(-armExponent))) := by
    have lo: (siteLaw pc).real (oneMarker n) ≤ 2*((siteLaw pc).real (fullPlaneArm 0 m)):=by linarith only [center]
    exact ((measureReal_mono (colored_in_marker (by omega))).trans (cmp n h2 (by omega)).2).trans
      (mul_le_mul_of_nonneg_left (lo.trans (mul_le_mul_of_nonneg_left (crit m mh).2 (by norm_num))) Bp.le)
  have denom:(1/2:ℝ)*n≤m:=by
    have z:(m:ℝ)+1=n:=by exact_mod_cast successor
    have two:(2:ℝ)≤n:=by exact_mod_cast h2
    linarith only [z,two]
  have pow:(m:ℝ)^(-armExponent)≤(1/2:ℝ)^(-armExponent)*(n:ℝ)^(-armExponent):=by
    rw [←Real.mul_rpow (by norm_num:0≤(1/2:ℝ)) np.le]
    exact Real.rpow_le_rpow_of_nonpos (by positivity) denom (neg_nonpos.mpr E.le)
  calc
    _ ≤ B*(2*(K*(m:ℝ)^(-armExponent))) := upper
    _ = (B*2*K)*(m:ℝ)^(-armExponent) := by ring
    _ ≤ (B*2*K)*((1/2:ℝ)^(-armExponent)*(n:ℝ)^(-armExponent)) := mul_le_mul_of_nonneg_left pow (by positivity)
    _ = (B*2*K*((1/2:ℝ)^(-armExponent)))*(n:ℝ)^(-armExponent) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (Real.rpow_nonneg np.le _)

#print axioms colored_word_upper
end KiwiLean.R404.Triangular.OrdinaryArms
