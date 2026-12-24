import Mathlib.MeasureTheory.Measure.FiniteMeasure
import Mathlib.MeasureTheory.Measure.Continuity
import Mathlib.MeasureTheory.Measure.Real
import Mathlib.Probability.IdentDistrib
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Tactic

/-! Rotational covariance of an annular cluster-area law implies that single
fixed test lines off the centre have no mass almost surely. The measure
itself need not be absolutely continuous, non-atomic, or integrable in
the randomness. Rational rotations are enough. -/
noncomputable section
namespace KiwiLean.R404.UnmarkedArea
open Set Filter MeasureTheory ProbabilityTheory Polynomial
open scoped ENNReal Topology Polynomial

private theorem finite_measure_of_escaping_sets {E : Type*} [MeasurableSpace E]
    (m : Measure E) [IsFiniteMeasure m] (D : ℕ → Set E) (md : ∀ n, MeasurableSet (D n))
    (escape : ∀ x, ∀ᶠ n in atTop, x ∉ D n) :
    Tendsto (fun n => m (D n)) atTop (𝓝 0) := by
  let T (n : ℕ) := ⋃ k : ℕ, ⋃ (_ : n ≤ k), D k
  have mt (n) : MeasurableSet (T n) :=
    MeasurableSet.iUnion (fun k => MeasurableSet.iUnion (fun _ => md k))
  have ant : Antitone T := by
    intro n k nk x hx
    obtain ⟨j,hj,hx⟩ := Set.mem_iUnion₂.mp hx
    exact Set.mem_iUnion₂.mpr ⟨j,nk.trans hj,hx⟩
  have zero : ⋂ n, T n = ∅ := by
    apply Set.eq_empty_iff_forall_notMem.mpr
    intro x h
    obtain ⟨n,hn⟩ := eventually_atTop.mp (escape x)
    obtain ⟨k,le,hx⟩ := Set.mem_iUnion₂.mp (Set.mem_iInter.mp h n)
    exact hn k le hx
  have ht := tendsto_measure_iInter_atTop (fun n => (mt n).nullMeasurableSet) ant
    (μ := m) ⟨0, measure_ne_top _ _⟩
  rw [zero,measure_empty] at ht
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => bot_le) (fun n => measure_mono (fun _ h => Set.mem_iUnion₂.mpr ⟨n,le_rfl,h⟩))

theorem random_mass_of_escaping_equal_laws {Ω E : Type*} [MeasurableSpace Ω] [MeasurableSpace E]
    (ρ : Measure Ω) [IsFiniteMeasure ρ] (area : Ω → FiniteMeasure E) (ma : Measurable area)
    (D : ℕ → Set E) (md : ∀ n, MeasurableSet (D n)) (escape : ∀ x, ∀ᶠ n in atTop, x ∉ D n)
    (symmetry : ∀ n, IdentDistrib (fun w => (area w : Measure E).real (D n))
      (fun w => (area w : Measure E).real (D 0)) ρ ρ) :
    ρ {w | (area w : Measure E) (D 0) ≠ 0} = 0 := by
  let mass := fun (n : ℕ) w => (area w : Measure E).real (D n)
  have mm n : Measurable (mass n) :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe (md n)).comp (measurable_subtype_coe.comp ma))
  have small (w : Ω) : Tendsto (fun n => mass n w) atTop (𝓝 0) := by
    have H := (ENNReal.tendsto_toReal (show (0:ℝ≥0∞) ≠ ∞ from ENNReal.zero_ne_top)).comp
      (finite_measure_of_escaping_sets (area w : Measure E) D md escape)
    simpa only [mass, Measure.real, Function.comp_def, ENNReal.toReal_zero] using H
  have null (δ : ℝ) (hd : 0 < δ) : ρ {w | δ ≤ mass 0 w} = 0 := by
    let B (n : ℕ) := {w | δ ≤ mass n w}
    have crit := finite_measure_of_escaping_sets ρ B
      (fun n => (mm n) measurableSet_Ici)
      (fun w => ((small w).eventually_lt_const hd).mono (fun n h => not_le.mpr h))
    have same (n) : ρ (B n) = ρ (B 0) := (symmetry n).measure_mem_eq measurableSet_Ici
    exact tendsto_nhds_unique tendsto_const_nhds (crit.congr same)
  apply measure_mono_null (t := ⋃ k : ℕ, {w | (1:ℝ)/(k+1:ℝ) ≤ mass 0 w}) _
    (measure_iUnion_null (fun k => null _ (by positivity)))
  intro w h
  have hp : 0 < mass 0 w := ENNReal.toReal_pos h (measure_ne_top _ _)
  obtain ⟨k,hk⟩ := exists_nat_one_div_lt hp
  exact Set.mem_iUnion.mpr ⟨k,hk.le⟩

/-- The line with unit normal ((1-t²)/(1+t²),2t/(1+t²)) and
signed distance a from the origin. The denominator is positive and
cancelled in this definition. At t=0 it is the line x=a. -/
def rationalRotatedLine (a t : ℝ) : Set (ℝ × ℝ) :=
  {z | (1-t^2)*z.1+2*t*z.2 = (1+t^2)*a}

theorem rationalRotatedLine_measurable (a t : ℝ) : MeasurableSet (rationalRotatedLine a t) :=
  (isClosed_eq (by fun_prop) continuous_const).measurableSet

/-- Every fixed point is on at most two of these lines when the line
misses the centre: membership is the vanishing of a nonzero quadratic. -/
theorem rationalRotatedLine_escapes {a : ℝ} (az : a ≠ 0) (z : ℝ × ℝ) :
    ∀ᶠ n : ℕ in atTop, z ∉ rationalRotatedLine a n := by
  let p : ℝ[X] := C (z.1-a) + C (2*z.2) * X - C (z.1+a)*X^2
  have nz : p ≠ 0 := by
    intro e
    have h1 := congrArg (fun q : ℝ[X] => q.eval 1) e
    have hm := congrArg (fun q : ℝ[X] => q.eval (-1)) e
    norm_num [p] at h1 hm
    exact az (by linarith)
  have h := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually (p.eventually_atTop_not_isRoot nz)
  filter_upwards [h] with n hn
  intro hit
  apply hn
  change (1-(n:ℝ)^2)*z.1+2*(n:ℝ)*z.2 = (1+(n:ℝ)^2)*a at hit
  change p.eval (n:ℝ) = 0
  simp only [p, eval_sub, eval_add, eval_mul, eval_C, eval_X, eval_pow]
  linarith only [hit]

/-- A random finite measure whose rotated line-mass laws agree gives no
mass to the original off-centre line almost surely. GPS conformal
covariance for rotations of a concentric annulus supplies the symmetry. -/
theorem rotation_forces_line_null {Ω : Type*} [MeasurableSpace Ω] (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (area : Ω → FiniteMeasure (ℝ × ℝ)) (ma : Measurable area) {a : ℝ} (az : a ≠ 0)
    (symmetry : ∀ n : ℕ, IdentDistrib (fun w => (area w : Measure (ℝ × ℝ)).real (rationalRotatedLine a n))
      (fun w => (area w : Measure (ℝ × ℝ)).real (rationalRotatedLine a 0)) ρ ρ) :
    ρ {w | (area w : Measure (ℝ × ℝ)) {z | z.1 = a} ≠ 0} = 0 := by
  simpa only [Nat.cast_zero,rationalRotatedLine,ne_eq,zero_pow (by decide : 2 ≠ 0),sub_zero,
    one_mul,mul_zero,zero_mul,add_zero] using
    random_mass_of_escaping_equal_laws ρ area ma (fun n => rationalRotatedLine a n)
      (fun n => rationalRotatedLine_measurable _ _) (rationalRotatedLine_escapes az) (by simpa only [Nat.cast_zero] using symmetry)

/-- Cartesian rotation taking the unit normal indexed by `t` onto the first coordinate.
This preserves the Euclidean quadratic form (not the product sup norm). -/
def rationalRotation (t : ℝ) (z : ℝ × ℝ) : ℝ × ℝ :=
  (((1-t^2)*z.1+2*t*z.2)/(1+t^2), (-2*t*z.1+(1-t^2)*z.2)/(1+t^2))

theorem rationalRotation_continuous (t : ℝ) : Continuous (rationalRotation t) := by
  unfold rationalRotation
  fun_prop

theorem rationalRotation_squared (t : ℝ) (z : ℝ × ℝ) :
    (rationalRotation t z).1^2 + (rationalRotation t z).2^2 = z.1^2 + z.2^2 := by
  have hn : (1+t^2) ≠ 0 := by positivity
  simp only [rationalRotation]
  field_simp
  ring

theorem rationalRotatedLine_preimage (t a : ℝ) :
    rationalRotation t ⁻¹' {z : ℝ × ℝ | z.1 = a} = rationalRotatedLine a t := by
  ext z
  change ((1-t^2)*z.1+2*t*z.2)/(1+t^2) = a ↔ _
  rw [div_eq_iff (by positivity)]
  change _ ↔ (1-t^2)*z.1+2*t*z.2 = (1+t^2)*a
  rw [mul_comm a]

/-- It suffices to know rotation-invariance of the law of the *whole measure*,
not invariance of individual samples or the existence of intensity densities. -/
theorem rotation_invariant_area_line_null {Ω : Type*} [MeasurableSpace Ω]
    (ρ : Measure Ω) [IsFiniteMeasure ρ]
    (area : Ω → FiniteMeasure (ℝ × ℝ)) (ma : Measurable area) {a : ℝ} (az : a ≠ 0)
    (hinv : ∀ n : ℕ, IdentDistrib (fun w => (area w).map (rationalRotation n)) area ρ ρ) :
    ρ {w | (area w : Measure (ℝ × ℝ)) {z | z.1 = a} ≠ 0} = 0 := by
  let L : Set (ℝ × ℝ) := {z | z.1 = a}
  have mL : MeasurableSet L := (isClosed_eq continuous_fst continuous_const).measurableSet
  let read := fun ν : FiniteMeasure (ℝ × ℝ) => (ν : Measure (ℝ × ℝ)).real L
  have mread : Measurable read :=
    ENNReal.measurable_toReal.comp ((Measure.measurable_coe mL).comp measurable_subtype_coe)
  have read_rot (n : ℕ) (w : Ω) : read ((area w).map (rationalRotation n)) =
      (area w : Measure (ℝ × ℝ)).real (rationalRotatedLine a n) := by
    change ((area w).map (rationalRotation n) : Measure (ℝ × ℝ)).real L = _
    simp only [Measure.real,(area w).map_apply' (rationalRotation_continuous n).measurable.aemeasurable mL,
      L, rationalRotatedLine_preimage]
  apply rotation_forces_line_null ρ area ma az
  intro n
  have H := (hinv n).comp mread
  simpa only [Function.comp_def, read_rot, read, L, rationalRotatedLine, zero_pow (by decide : 2 ≠ 0),
    sub_zero, mul_zero, zero_mul, one_mul, add_zero] using H

#print axioms rotation_invariant_area_line_null
#print axioms random_mass_of_escaping_equal_laws
#print axioms rotation_forces_line_null
end KiwiLean.R404.UnmarkedArea
end

