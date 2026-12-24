import KiwiLean.R007.ExponentialMoments
import KiwiLean.R007.RoundingMSE
/-! All-order moment input for the actual initial wing. Constants are
uniform down to mesh h→0, where a raw geometric moment estimate has no
uniform content. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Set

theorem scaled_geom_mean_le_one (h:ℝ) (hh:0<h) :
    0≤h*geoMean (expSuccess h hh) ∧ h*geoMean (expSuccess h hh)≤1 := by
  let r:=Real.exp (-h)
  have r0:0<r:=Real.exp_pos _
  have rl:r<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hm:geoMean (expSuccess h hh)=r/(1-r):=by dsimp [geoMean,expSuccess,r];rw [sub_sub_cancel]
  rw [hm];constructor
  · positivity
  · rw [←mul_div_assoc,div_le_one (sub_pos.mpr rl)]
    have A:=mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) r0.le
    have B:Real.exp h*r=1:=by dsimp [r];rw [←Real.exp_add];simp
    nlinarith only [A,B]

theorem scaled_geom_abs_pow_bound (h:ℝ) (hh:0<h) (k:ℕ) {x:ℝ} (hx:0≤x) :
    |h*centeredGeo (expSuccess h hh) (rounded h x)|^k ≤ 1+x^k := by
  let v:=h*centeredGeo (expSuccess h hh) (rounded h x)
  have E : v=h*(rounded h x:ℝ)-h*geoMean (expSuccess h hh) := by unfold v centeredGeo;ring
  have B:=scaled_geom_mean_le_one h hh
  have C:= (roundingLoss_bounds hh hx).1
  change 0≤x-h*(rounded h x:ℝ) at C
  have D:0≤h*(rounded h x:ℝ):=by positivity
  by_cases hv:0≤v
  · change |v|^k≤_
    rw [abs_of_nonneg hv]
    exact (pow_le_pow_left₀ hv (show v≤x by linarith only [E,C,B.1]) k).trans (by linarith)
  · change |v|^k≤_
    rw [abs_of_neg (lt_of_not_ge hv)]
    have N : -v≤1 := by linarith only [E,B.2,D]
    have K:=pow_le_pow_left₀ (neg_nonneg.mpr (le_of_not_ge hv)) N k
    simpa only [one_pow] using K.trans (show (1:ℝ)^k≤1+x^k by simp [pow_nonneg hx k])

/-- Uniform for all h>0 and every integer order k, including h=1/M. -/
theorem uniform_scaled_geom_moment (h:ℝ) (hh:0<h) (k:ℕ) :
    (∫n:ℕ,|h*centeredGeo (expSuccess h hh) n|^k ∂geometricMeasure (expSuccess h hh))
      ≤ 1+(k.factorial:ℝ) := by
  let F(n:ℕ):ℝ:=|h*centeredGeo (expSuccess h hh) n|^k
  have A:Integrable (fun x:ℝ=>1+x^k) unitExp :=
    (integrable_const 1).add (Integrable.of_integral_ne_zero (by rw [unitExp_pow_moment];positivity))
  have C:∀ᵐx ∂unitExp,F (rounded h x)≤1+x^k :=
    unitExp_nonnegative.mono fun _ hx=>scaled_geom_abs_pow_bound h hh k hx
  have D:Integrable (fun x=>F (rounded h x)) unitExp := A.mono' (by
    exact ((measurable_of_countable F).comp (measurable_rounded h)).aestronglyMeasurable) (by
      filter_upwards [C] with x hx
      rw [Real.norm_eq_abs,abs_of_nonneg (show 0≤F (rounded h x) by dsimp [F];positivity)];exact hx)
  change ∫n,F n ∂geometricMeasure (expSuccess h hh) ≤ _
  rw [←rounded_unitExp_law h hh,integral_map (measurable_rounded h).aemeasurable (measurable_of_countable F).aestronglyMeasurable]
  have A1:Integrable (fun x:ℝ=>x^k) unitExp := Integrable.of_integral_ne_zero (by rw [unitExp_pow_moment];positivity)
  have U:=integral_mono_ae D A C
  rwa [integral_add (integrable_const 1) A1,integral_const,probReal_univ,one_smul,unitExp_pow_moment] at U

#print axioms uniform_scaled_geom_moment
end KiwiLean.R007.BlockFourier
