import KiwiLean.R007.GeometricGaussian
import Mathlib.Probability.Distributions.Exponential
import Mathlib.MeasureTheory.Function.Floor
/-! An actual quantile coupling for the initial partition wing.
On one common exponential-noise space it is literally floor(E/h),
with an atom calculation and deterministic centered rounding cost. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Set
open scoped ENNReal

def unitExp : Measure ℝ := expMeasure 1
instance : IsProbabilityMeasure unitExp := isProbabilityMeasure_expMeasure (by norm_num)
instance : NullSingletonClass unitExp := by
  change NullSingletonClass (volume.withDensity (gammaPDF 1 1));infer_instance

theorem unitExp_prefix {x:ℝ} (hx:0≤x) :
    unitExp.real (Iio x) = 1-Real.exp (-x) := by
  have H := cdf_expMeasure_eq (r:=1) (by norm_num) x
  rw [←show unitExp=expMeasure 1 from rfl, cdf_eq_real,ite_eq_left hx,one_mul] at H
  exact (congrArg ENNReal.toReal (measure_congr (μ:=unitExp) Iio_ae_eq_Iic)).trans H

theorem unitExp_nonnegative : ∀ᵐx ∂unitExp, 0≤x := by
  have H : unitExp (Iio 0)=0 := (measureReal_eq_zero_iff (measure_ne_top _ _)).mp (by simp [unitExp_prefix le_rfl])
  rw [ae_iff];simpa only [not_le] using (show unitExp {a:ℝ|a<0}=0 from H)

def rounded (h x:ℝ) : ℕ := ⌊x/h⌋₊

@[fun_prop] theorem measurable_rounded (h:ℝ) : Measurable (rounded h) :=
  Nat.measurable_floor.comp (measurable_id.div_const h)

def expSuccess (h:ℝ) (hh:0<h) : unitInterval :=
  ⟨1-Real.exp (-h),sub_nonneg.mpr (Real.exp_le_one_iff.mpr (neg_nonpos.mpr hh.le)),
    sub_le_self _ (Real.exp_pos _).le⟩

theorem expSuccess_ne (h:ℝ) (hh:0<h) : expSuccess h hh≠0 := by
  have P := sub_pos.mpr (Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh))
  exact fun H=>P.ne' (congrArg Subtype.val H)

theorem rounded_unitExp_law (h:ℝ) (hh:0<h) :
    unitExp.map (rounded h) = geometricMeasure (expSuccess h hh) := by
  apply ext_iff_measureReal_singleton.mpr;intro m
  rw [measureReal_def,Measure.map_apply (measurable_rounded h) (measurableSet_singleton m),←measureReal_def]
  have E : ((rounded h)⁻¹' ({m}:Set ℕ)) =ᵐ[unitExp] Ico ((m:ℝ)*h) (((m:ℝ)+1)*h) := by
    filter_upwards [unitExp_nonnegative] with x hx
    apply propext
    change ⌊x/h⌋₊=m ↔ _ ≤ x ∧ x < _
    rw [Nat.floor_eq_iff (div_nonneg hx hh.le),le_div_iff₀ hh,div_lt_iff₀ hh]
  rw [show unitExp.real ((rounded h)⁻¹' ({m}:Set ℕ)) = unitExp.real (Ico ((m:ℝ)*h) (((m:ℝ)+1)*h)) from
    congrArg ENNReal.toReal (measure_congr E)]
  have J : Ico ((m:ℝ)*h) (((m:ℝ)+1)*h) = Iio (((m:ℝ)+1)*h) \ Iio ((m:ℝ)*h) := by
    ext x; simp [Set.mem_Ico]
  have m0:0≤(m:ℝ)*h := by positivity
  have m1:0≤((m:ℝ)+1)*h := by positivity
  rw [J,measureReal_sdiff (Iio_subset_Iio (by linarith)) measurableSet_Iio,
    unitExp_prefix m1, unitExp_prefix m0,geometricMeasure_real_singleton (expSuccess_ne h hh)]
  change _=(1-(1-Real.exp (-h)))^m*(1-Real.exp (-h))
  rw [sub_sub_cancel,←Real.exp_nat_mul,show -(((m:ℝ)+1)*h) = -((m:ℝ)*h)+(-h) by ring,Real.exp_add]
  rw [show (m:ℝ)*(-h) = -((m:ℝ)*h) by ring];ring

/-- Uniform deterministic centered error, including h=O(L/M) at the
actual lattice step. This is the small-block strong coupling seed. -/
theorem centered_round_error {h x:ℝ} (hh:0<h) (hx:0≤x) :
    |h*centeredGeo (expSuccess h hh) (rounded h x) - (x-1)| ≤ h := by
  let r:=Real.exp (-h)
  have r0:0<r:=Real.exp_pos _
  have rl:r<1:=Real.exp_lt_one_iff.mpr (neg_lt_zero.mpr hh)
  have hp:0<1-r:=sub_pos.mpr rl
  have hm : geoMean (expSuccess h hh)=r/(1-r) := by dsimp [geoMean,expSuccess,r];rw [sub_sub_cancel]
  have mhigh : h*(r/(1-r))≤1 := by
    rw [←mul_div_assoc,div_le_one hp]
    have A := mul_le_mul_of_nonneg_right (Real.add_one_le_exp h) r0.le
    have B : Real.exp h*r=1 := by dsimp [r];rw [←Real.exp_add];simp
    nlinarith only [A,B]
  have mlow : 1-h≤h*(r/(1-r)) := by
    rw [←mul_div_assoc,le_div_iff₀ hp]
    have A := Real.add_one_le_exp (-h)
    change _≤r at A;nlinarith only [A]
  have fl := Nat.floor_le (div_nonneg hx hh.le)
  have fu := Nat.lt_floor_add_one (x/h)
  have left := (le_div_iff₀ hh).mp fl
  have right := (div_lt_iff₀ hh).mp fu
  rw [centeredGeo,hm]
  change |h*((⌊x/h⌋₊:ℝ)-r/(1-r))-(x-1)|≤h
  apply abs_le.mpr;constructor <;> nlinarith only [left,right,mhigh,mlow]

#print axioms rounded_unitExp_law
#print axioms centered_round_error
end KiwiLean.R007.BlockFourier
