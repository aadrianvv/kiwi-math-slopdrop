import KiwiLean.R404.Dec24LiteralNolinOneArm
import KiwiLean.R404.Dec24CriticalBoxArms
/-! Restoring the origin and shifting the outer colored layer changes a published
marker-arm bound by an absolute factor, not by a different critical exponent. -/
noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms
open Set Filter MeasureTheory
open scoped ENNReal Topology
theorem colored_word_lower {p:Set.Icc (0:ℝ) 1}{a B k K:ℝ}{n:ℕ}
    (pq:(1/4:ℝ)≤p)(ap:0<a)(kp:0<k)(npos:0<n)
    (crit:∀ m:ℕ,0<m→BoxPowers KiwiLean.R398.Arm.critical k K m)
    (cmp:∀ m:ℕ,2≤m→m≤n+1→
       a*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m) ≤ (siteLaw p).real (oneMarker m) ∧
       (siteLaw p).real (oneMarker m) ≤ B*(siteLaw KiwiLean.R398.Arm.critical).real (oneMarker m)) :
    ((1/4:ℝ)*a*k*2^(-armExponent))*(n:ℝ)^(-armExponent) ≤ (siteLaw p).real (fullPlaneArm 0 n) := by
  let pc:=KiwiLean.R398.Arm.critical
  have E:0<armExponent:=by norm_num [armExponent]
  have np:0<(n:ℝ):=by exact_mod_cast npos
  have near: a*(siteLaw pc).real (fullPlaneArm 0 (n+1)) ≤ (siteLaw p).real (oneMarker (n+1)) :=
    (mul_le_mul_of_nonneg_left (measureReal_mono (colored_in_marker (by omega))) ap.le).trans
       (cmp _ (by omega) le_rfl).1
  have low: (1/4:ℝ)*(a*(k*((n+1:ℕ):ℝ)^(-armExponent))) ≤ (siteLaw p).real (fullPlaneArm 0 n) :=
    (mul_le_mul pq ((mul_le_mul_of_nonneg_left (crit _ (by omega)).1 ap.le).trans near)
       (by positivity) p.2.1).trans (origin_factor _)
  have pow: 2^(-armExponent)*(n:ℝ)^(-armExponent) ≤ ((n+1:ℕ):ℝ)^(-armExponent) := by
    rw [←Real.mul_rpow (by norm_num:0≤(2:ℝ)) np.le]
    apply Real.rpow_le_rpow_of_nonpos (by positivity)
    · push_cast
      linarith only [show (1:ℝ)≤n by exact_mod_cast (show 1≤n by omega)]
    · exact neg_nonpos.mpr E.le
  calc
    _ = ((1/4:ℝ)*a*k)*(2^(-armExponent)*(n:ℝ)^(-armExponent)) := by ring
    _ ≤ ((1/4:ℝ)*a*k)*((n+1:ℕ):ℝ)^(-armExponent) := mul_le_mul_of_nonneg_left pow (by positivity)
    _ = (1/4:ℝ)*(a*(k*((n+1:ℕ):ℝ)^(-armExponent))) := by ring
    _ ≤ _ := low

#print axioms colored_word_lower
end KiwiLean.R404.Triangular.OrdinaryArms
