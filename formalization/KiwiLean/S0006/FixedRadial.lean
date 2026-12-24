import KiwiLean.S0006.ShallowBody
import KiwiLean.S0006.Starbody

/-! Exact positive continuous radial function and zero centroid of the shallow
cylinder. Its gauge below has no singularity on the sphere, including at the
poles and in directions perpendicular to the axis. -/
namespace KiwiLean.S0006
open Set Metric MeasureTheory
open scoped InnerProductSpace

noncomputable def shallowScalarGauge (s z r : ℝ) : ℝ :=
  max |z| (r - s*z^2 / (max |z| r))

lemma shallowScalarGauge_unit {s z r : ℝ} (hs : 0 ≤ s) (hr : 0 ≤ r) :
    shallowScalarGauge s z r ≤ 1 ↔ |z| ≤ 1 ∧ r^2-r-s*z^2 ≤ 0 := by
  by_cases hh : r ≤ |z|
  · have hh' : r-s*z^2/max |z| r ≤ |z| := by
      have hw : 0 ≤ s*z^2/max |z| r := div_nonneg (mul_nonneg hs (sq_nonneg _)) (hr.trans (le_max_right _ _))
      linarith
    rw [shallowScalarGauge,max_eq_left hh']
    constructor
    · intro hz
      exact ⟨hz,by nlinarith [mul_nonneg hr (sub_nonneg.mpr (hh.trans hz)),mul_nonneg hs (sq_nonneg z)]⟩
    · exact And.left
  · have hr' : 0 < r := (abs_nonneg z).trans_lt (lt_of_not_ge hh)
    rw [shallowScalarGauge,max_eq_right (lt_of_not_ge hh).le,max_le_iff]
    apply and_congr_right
    intro _
    constructor
    · intro h
      have hh := (le_div_iff₀ hr').mp (show r-1 ≤ s*z^2/r by linarith)
      nlinarith
    · intro h
      have hh := (le_div_iff₀ hr').mpr (show (r-1)*r ≤ s*z^2 by nlinarith)
      linarith

lemma shallowScalarGauge_homogeneous (s z r t : ℝ) (ht : 0 ≤ t) :
    shallowScalarGauge s (t*z) (t*r) = t*shallowScalarGauge s z r := by
  by_cases h0 : t = 0
  · simp [shallowScalarGauge,h0]
  let M := max |z| r
  have hw : max |t*z| (t*r) = t*M := by
    rw [abs_mul,abs_of_nonneg ht]
    exact (mul_max_of_nonneg _ _ ht).symm
  have hc : t*r - s*(t*z)^2/(t*M) = t*(r-s*z^2/M) := by
    by_cases hz : M = 0
    · simp [hz]
    · field_simp [h0,hz]
  calc
    shallowScalarGauge s (t*z) (t*r) = max (t*|z|) (t*r - s*(t*z)^2/(t*M)) := by
      rw [shallowScalarGauge,hw,abs_mul,abs_of_nonneg ht]
    _ = max (t*|z|) (t*(r-s*z^2/M)) := by rw [hc]
    _ = _ := (mul_max_of_nonneg _ _ ht).symm

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

lemma shallow_denom_pos (e : E) (he : ‖e‖ = 1) (u : sphere (0:E) 1) :
    0 < max |axial e (u:E)| ‖transverse e u‖ := by
  have hn : ‖(u:E)‖ = 1 := by simp
  by_contra! h
  have hp := norm_decompose e he (u:E)
  have hz : axial e (u:E) = 0 := abs_eq_zero.mp (le_antisymm (le_max_left _ _ |>.trans h) (abs_nonneg _))
  have hr : ‖transverse e (u:E)‖ = 0 := le_antisymm ((le_max_right _ _).trans h) (norm_nonneg _)
  rw [hn,hz,hr] at hp
  norm_num at hp

lemma shallow_gauge_pos (s : ℝ) (e : E) (he : ‖e‖ = 1) (u : sphere (0:E) 1) :
    0 < shallowScalarGauge s (axial e (u:E)) ‖transverse e u‖ := by
  by_cases hz : axial e (u:E) = 0
  · have hp := shallow_denom_pos e he u
    have ht : 0 < ‖transverse e (u:E)‖ := by
      simpa only [hz,abs_zero,max_eq_right (norm_nonneg _)] using hp
    simpa only [shallowScalarGauge,hz,abs_zero,zero_pow (by decide : 2 ≠ 0),mul_zero,zero_div,sub_zero,max_eq_right (norm_nonneg _)] using ht
  · exact (abs_pos.mpr hz).trans_le (le_max_left _ _)

noncomputable def shallowRadius (s : ℝ) (e : E) (u : sphere (0:E) 1) : ℝ :=
  (shallowScalarGauge s (axial e (u:E)) ‖transverse e u‖)⁻¹

theorem shallow_radius_pos (s : ℝ) (e : E) (he : ‖e‖ = 1) (u : sphere (0:E) 1) :
    0 < shallowRadius s e u := inv_pos.mpr (shallow_gauge_pos s e he u)

theorem shallow_radius_continuous (s : ℝ) (e : E) (he : ‖e‖ = 1) :
    Continuous (shallowRadius s e) := by
  have ha : Continuous (fun u : sphere (0:E) 1 => axial e (u:E)) :=
    continuous_const.inner continuous_subtype_val
  have hr : Continuous (fun u : sphere (0:E) 1 => ‖transverse e u‖) :=
    (continuous_subtype_val.sub (ha.smul continuous_const)).norm
  exact (ha.abs.max (hr.sub ((continuous_const.mul (ha.pow 2)).div (ha.abs.max hr)
    (fun u => (shallow_denom_pos e he u).ne')))).inv₀ (fun u => (shallow_gauge_pos s e he u).ne')

theorem shallow_radial {s : ℝ} (hs : 0 ≤ s) (e : E) (he : ‖e‖ = 1)
    (u : sphere (0:E) 1) (t : ℝ) (ht : 0 ≤ t) :
    t • (u:E) ∈ shallowBody s e ↔ t ≤ shallowRadius s e u := by
  change (|axial e (t • (u:E))| ≤ 1 ∧ ‖transverse e (t • (u:E))‖^2 - ‖transverse e (t • (u:E))‖ - s*(axial e (t • (u:E)))^2 ≤ 0) ↔ _
  rw [← shallowScalarGauge_unit hs (norm_nonneg _)]
  simp only [map_smul,smul_eq_mul,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]
  rw [shallowScalarGauge_homogeneous s _ _ t ht,shallowRadius,← one_div,le_div_iff₀ (shallow_gauge_pos s e he u)]

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem shallow_centroid (s : ℝ) (e : E) : (⨍ x in shallowBody s e, x) = 0 := by
  classical
  let f : E → E := (shallowBody s e).indicator (fun x => x)
  have hodd : ∀ x, f (-x) = -f x := by
    intro x
    by_cases h : x ∈ shallowBody s e
    · simp [f,h,(shallow_symmetric s e x).mp h]
    · have h' : -x ∉ shallowBody s e := fun hm => h ((shallow_symmetric s e x).mpr hm)
      simp [f,h,h']
  have hh := integral_neg_eq_self f (volume : Measure E)
  simp_rw [hodd] at hh
  rw [integral_neg] at hh
  let v := ∫ x, f x
  change -v = v at hh
  have hv : (2:ℝ) • v = 0 := calc
    _ = v + v := two_smul ℝ v
    _ = -v + v := congrArg (· + v) hh.symm
    _ = 0 := neg_add_cancel _
  have hzero : (∫ x in shallowBody s e, x) = 0 := by
    rw [← integral_indicator (shallow_closed s e).measurableSet]
    exact (smul_eq_zero.mp hv).resolve_left (by norm_num)
  rw [setAverage_eq,hzero,smul_zero]

end KiwiLean.S0006
#print axioms KiwiLean.S0006.shallow_radial
