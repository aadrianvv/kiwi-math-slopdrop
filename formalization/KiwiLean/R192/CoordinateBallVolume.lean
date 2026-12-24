module

public import KiwiLean.R192.HomogeneousVolumeIntegral
public import Mathlib.MeasureTheory.Integral.Gamma
public import Mathlib.MeasureTheory.Integral.Pi
public import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta

@[expose] public section

/-! # The exact coordinate volume-product benchmark for R192

The one-coordinate Gamma integral multiplies over actual Lebesgue
coordinates. The radial theorem supplies the denominator. No shape,
determinant moment, or comparison theorem for general subspaces enters.
-/

namespace KiwiLean.R192.CoordinateBallVolume

open MeasureTheory Module Set Filter
open scoped ENNReal BigOperators Topology
noncomputable section

variable {n : ℕ}

def coordinateGauge (p : ℝ) (x : Fin n → ℝ) : ℝ := ∑ i, |x i| ^ p

/-- The actual closed coordinate ball: no choice of Haar normalization. -/
def coordinateUnitBall (n : ℕ) (p : ℝ) : Set (Fin n → ℝ) := {x | coordinateGauge p x ≤ 1}

def coordinateOpenBall (n : ℕ) (p : ℝ) : Set (Fin n → ℝ) := {x | coordinateGauge p x < 1}

/-- The volume formula before multiplying the two conjugate factors. -/
def ballVolumeFormula (n : ℕ) (p : ℝ) : ℝ :=
  (2 * Real.Gamma (1 + 1 / p)) ^ n / Real.Gamma (1 + (n : ℝ) / p)

theorem coordinateGauge_nonneg (p : ℝ) (x : Fin n → ℝ) : 0 ≤ coordinateGauge p x :=
  Finset.sum_nonneg (fun i _ => Real.rpow_nonneg (abs_nonneg (x i)) p)

theorem coordinateGauge_measurable {p : ℝ} (hp : 0 < p) :
    Measurable (coordinateGauge (n := n) p) := by
  exact (continuous_finsetSum _ (fun i _ =>
    (Real.continuous_rpow_const hp.le).comp (continuous_abs.comp (continuous_apply i)))).measurable

theorem coordinateGauge_homogeneous (p c : ℝ) (x : Fin n → ℝ) (hc : 0 < c) :
    coordinateGauge p (c • x) = c ^ p * coordinateGauge p x := by
  unfold coordinateGauge
  rw [Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Pi.smul_apply, smul_eq_mul, abs_mul, abs_of_pos hc, Real.mul_rpow hc.le (abs_nonneg _)]

private def scalarKernel (p x : ℝ) : ℝ := Real.exp (- |x| ^ p)

private theorem scalarKernel_integrable {p : ℝ} (hp : 0 < p) :
    Integrable (scalarKernel p) := by
  have onPositive : IntegrableOn (scalarKernel p) (Ioi 0) := by
    have half : IntegrableOn (fun x : ℝ => Real.exp (-x ^ p)) (Ioi 0) := by
      simpa only [Real.rpow_zero, one_mul] using
        (integrableOn_rpow_mul_exp_neg_rpow (p := p) (s := 0) (by norm_num) hp)
    exact half.congr_fun (fun x hx => by rw [scalarKernel, abs_of_pos hx]) measurableSet_Ioi
  have onNegative : IntegrableOn (scalarKernel p) (Iic 0) := by
    rw [← Measure.map_neg_eq_self (volume : Measure ℝ)]
    have hneg : MeasurableEmbedding (fun x : ℝ => -x) :=
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [hneg.integrableOn_map_iff]
    simp only [Function.comp_def, scalarKernel, abs_neg, neg_preimage, neg_Iic, neg_zero]
    exact Iff.mpr integrableOn_Ici_iff_integrableOn_Ioi onPositive
  rw [← integrableOn_univ, ← Iic_union_Ioi (a := (0 : ℝ)), integrableOn_union]
  exact ⟨onNegative, onPositive⟩

/-- One real coordinate contributes two times its half-line Gamma integral. -/
theorem integral_one_coordinate {p : ℝ} (hp : 0 < p) :
    (∫ x : ℝ, Real.exp (- |x| ^ p)) = 2 * Real.Gamma (1 + 1 / p) := by
  rw [integral_comp_abs (f := fun x => Real.exp (-x ^ p)),
    integral_exp_neg_rpow hp, add_comm (1 / p) 1]

private theorem coordinateKernel_eq_prod (p : ℝ) (x : Fin n → ℝ) :
    Real.exp (-(coordinateGauge p x)) = ∏ i, scalarKernel p (x i) := by
  rw [coordinateGauge, ← Finset.sum_neg_distrib, Real.exp_sum]
  rfl

theorem lintegral_coordinate_exp {p : ℝ} (hp : 0 < p) :
    (∫⁻ x : Fin n → ℝ, ENNReal.ofReal (Real.exp (-(coordinateGauge p x)))) =
      ENNReal.ofReal ((2 * Real.Gamma (1 + 1 / p)) ^ n) := by
  have integrable : Integrable (fun x : Fin n → ℝ => Real.exp (-(coordinateGauge p x))) := by
    simp_rw [coordinateKernel_eq_prod]
    exact Integrable.fintype_prod (fun _ => scalarKernel_integrable hp)
  rw [← ofReal_integral_eq_lintegral_ofReal integrable
    (Filter.Eventually.of_forall (fun _ => Real.exp_nonneg _))]
  simp_rw [coordinateKernel_eq_prod]
  rw [integral_fintype_prod_volume_eq_pow, Fintype.card_fin, show
    (∫ x : ℝ, scalarKernel p x) = 2 * Real.Gamma (1 + 1 / p) from integral_one_coordinate hp]

theorem ballVolumeFormula_pos {p : ℝ} (hp : 0 < p) : 0 < ballVolumeFormula n p :=
  div_pos (pow_pos (mul_pos (by norm_num) (Real.Gamma_pos_of_pos (by positivity))) _)
    (Real.Gamma_pos_of_pos (by positivity))

/-- The exact open coordinate-ball formula from the published radial
identity and the product of actual one-dimensional integrals. -/
theorem volume_coordinateOpenBall {p : ℝ} (hp : 0 < p) :
    volume (coordinateOpenBall n p) = ENNReal.ofReal (ballVolumeFormula n p) := by
  have radial := HomogeneousVolumeIntegral.lintegral_exp_neg_homogeneous hp
    (coordinateGauge (n := n) p) (coordinateGauge_measurable hp) (coordinateGauge_nonneg p)
    (fun c x hc => coordinateGauge_homogeneous p c x hc)
  rw [lintegral_coordinate_exp hp, Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at radial
  let G := Real.Gamma (1 + (n : ℝ) / p)
  have hg : 0 < G := Real.Gamma_pos_of_pos (by positivity)
  have hn0 : ENNReal.ofReal G ≠ 0 := (ENNReal.ofReal_pos.mpr hg).ne'
  change ENNReal.ofReal ((2 * Real.Gamma (1 + 1 / p)) ^ n) =
    ENNReal.ofReal G * volume (coordinateOpenBall n p) at radial
  calc
    _ = (ENNReal.ofReal G * volume (coordinateOpenBall n p)) / ENNReal.ofReal G := by
      rw [mul_comm (ENNReal.ofReal G), ENNReal.mul_div_cancel_right hn0 ENNReal.ofReal_ne_top]
    _ = ENNReal.ofReal (ballVolumeFormula n p) := by
      rw [← radial, ballVolumeFormula, ENNReal.ofReal_div_of_pos hg]

/-- The boundary has no volume: compare the closed unit sublevel with
each strictly larger open sublevel, using positive homogeneous scaling
and letting its level decrease to one. -/
theorem volume_closed_eq_open {p : ℝ} (hp : 0 < p) :
    volume (coordinateUnitBall n p) = volume (coordinateOpenBall n p) := by
  let opened := volume (coordinateOpenBall n p)
  let closed := volume (coordinateUnitBall n p)
  let α : ℝ := (n : ℝ) / p
  have openFin : opened ≠ ⊤ := by
    change volume (coordinateOpenBall n p) ≠ ⊤
    rw [volume_coordinateOpenBall hp]
    exact ENNReal.ofReal_ne_top
  have upper (t : ℝ) (ht : 1 < t) : closed ≤ ENNReal.ofReal (t ^ α) * opened := by
    calc
      _ ≤ volume {x : Fin n → ℝ | coordinateGauge p x < t} :=
        measure_mono (fun x hx => lt_of_le_of_lt hx ht)
      _ = _ := by
        have exactScale := HomogeneousVolumeIntegral.volume_strict_sublevel hp
          (zero_lt_one.trans ht) (coordinateGauge (n := n) p)
          (fun c x hc => coordinateGauge_homogeneous p c x hc)
        rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin] at exactScale
        exact exactScale
  have closedFin : closed ≠ ⊤ :=
    ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top openFin) (upper 2 (by norm_num))
  have upperReal (t : ℝ) (ht : 1 < t) : closed.toReal ≤ t ^ α * opened.toReal := by
    have h := ENNReal.toReal_mono (ENNReal.mul_ne_top ENNReal.ofReal_ne_top openFin) (upper t ht)
    simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (Real.rpow_nonneg (zero_lt_one.trans ht).le _)] using h
  have limit : Tendsto (fun t : ℝ => t ^ α * opened.toReal) (𝓝[>] (1 : ℝ)) (𝓝 opened.toReal) := by
    have cont : Continuous (fun t : ℝ => t ^ α * opened.toReal) :=
      (Real.continuous_rpow_const (by dsimp [α]; positivity)).mul continuous_const
    have atOne : ContinuousWithinAt (fun t : ℝ => t ^ α * opened.toReal) (Ioi 1) 1 :=
      cont.continuousAt.continuousWithinAt
    simpa only [ContinuousWithinAt, Real.one_rpow, one_mul] using atOne
  change closed = opened
  apply le_antisymm
  · have around : ∀ᶠ t in 𝓝[>] (1 : ℝ), 1 < t :=
      (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))
    have bound : closed.toReal ≤ opened.toReal :=
      ge_of_tendsto limit (Filter.Eventually.mono around upperReal)
    rw [← ENNReal.ofReal_toReal closedFin, ← ENNReal.ofReal_toReal openFin]
    exact ENNReal.ofReal_le_ofReal bound
  · apply measure_mono
    intro x hx
    change coordinateGauge p x ≤ 1
    exact le_of_lt (show coordinateGauge p x < 1 from hx)

/-- The actual closed coordinate unit ball has the same formula. -/
theorem volume_coordinateUnitBall {p : ℝ} (hp : 0 < p) :
    volume (coordinateUnitBall n p) = ENNReal.ofReal (ballVolumeFormula n p) := by
  rw [volume_closed_eq_open hp, volume_coordinateOpenBall hp]

/-- Positive real Lebesgue volume, rather than just an ENNReal identity. -/
theorem volume_coordinateUnitBall_toReal {p : ℝ} (hp : 0 < p) :
    (volume (coordinateUnitBall n p)).toReal = ballVolumeFormula n p := by
  rw [volume_coordinateUnitBall hp, ENNReal.toReal_ofReal (ballVolumeFormula_pos hp).le]

/-- The Euclidean-coordinate spellings used by the finite-dimensional
atomic/general arguments use exactly the same normalization of Lebesgue measure. -/
theorem volume_euclidean_strict {p : ℝ} (hp : 0 < p) :
    volume {x : EuclideanSpace ℝ (Fin n) | coordinateGauge p (WithLp.ofLp x) < 1} =
      ENNReal.ofReal (ballVolumeFormula n p) := by
  change volume (WithLp.ofLp ⁻¹' coordinateOpenBall n p) = _
  have measurableBall : MeasurableSet (coordinateOpenBall n p) :=
    measurableSet_lt (coordinateGauge_measurable hp) measurable_const
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableBall.nullMeasurableSet,
    volume_coordinateOpenBall hp]

theorem volume_euclidean_closed {p : ℝ} (hp : 0 < p) :
    volume {x : EuclideanSpace ℝ (Fin n) | coordinateGauge p (WithLp.ofLp x) ≤ 1} =
      ENNReal.ofReal (ballVolumeFormula n p) := by
  change volume (WithLp.ofLp ⁻¹' coordinateUnitBall n p) = _
  have measurableBall : MeasurableSet (coordinateUnitBall n p) :=
    measurableSet_le (coordinateGauge_measurable hp) measurable_const
  rw [(PiLp.volume_preserving_ofLp (Fin n)).measure_preimage measurableBall.nullMeasurableSet,
    volume_coordinateUnitBall hp]

/-- The literal benchmark obtained from the moment calculation in
R192 §4. The reflected numerator is evaluated at π/p. -/
def reflectionBenchmark (n : ℕ) (p : ℝ) : ℝ :=
  let q := p / (p - 1)
  (4 * Real.pi * (p - 1) / (p ^ 2 * Real.sin (Real.pi / p))) ^ n /
    (Real.Gamma (1 + (n : ℝ) / p) * Real.Gamma (1 + (n : ℝ) / q))

private theorem conjugate_pos {p : ℝ} (hp : 1 < p) : 0 < p / (p - 1) :=
  div_pos (zero_lt_one.trans hp) (sub_pos.mpr hp)

private theorem sine_pi_div_pos {p : ℝ} (hp : 1 < p) : 0 < Real.sin (Real.pi / p) :=
  Real.sin_pos_of_pos_of_lt_pi (div_pos Real.pi_pos (zero_lt_one.trans hp))
    (div_lt_self Real.pi_pos hp)

private theorem reciprocal_conjugate {p : ℝ} (hp : 1 < p) :
    1 / (p / (p - 1)) = 1 - 1 / p := by
  rw [one_div, inv_div, sub_div, div_self (zero_lt_one.trans hp).ne']

/-- Gamma recurrence and reflection, retaining the exact sine and
powers printed in the proof. -/
theorem conjugate_gamma_numerator {p : ℝ} (hp : 1 < p) :
    let q := p / (p - 1)
    (2 * Real.Gamma (1 + 1 / p)) * (2 * Real.Gamma (1 + 1 / q)) =
      4 * Real.pi * (p - 1) / (p ^ 2 * Real.sin (Real.pi / p)) := by
  intro q
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q := conjugate_pos hp
  have hpSin : Real.sin (Real.pi / p) ≠ 0 := (sine_pi_div_pos hp).ne'
  have recip : 1 / q = 1 - 1 / p := reciprocal_conjugate hp
  have reflect : Real.Gamma (1 / p) * Real.Gamma (1 / q) = Real.pi / Real.sin (Real.pi / p) := by
    rw [recip, Real.Gamma_mul_Gamma_one_sub, mul_one_div]
  have recurrence (x : ℝ) (hx : 0 < x) :
      Real.Gamma (1 + 1 / x) = (1 / x) * Real.Gamma (1 / x) := by
    rw [add_comm, Real.Gamma_add_one (one_div_pos.mpr hx).ne']
  calc
    _ = 4 * ((1 / p) * (1 / q)) * (Real.Gamma (1 / p) * Real.Gamma (1 / q)) := by
      rw [recurrence p hp₀, recurrence q hq]
      ring
    _ = _ := by
      rw [reflect, recip]
      field_simp [hp₀.ne', hpSin]

theorem reflectionBenchmark_pos {p : ℝ} (hp : 1 < p) : 0 < reflectionBenchmark n p := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq := conjugate_pos hp
  have base : 0 < 4 * Real.pi * (p - 1) / (p ^ 2 * Real.sin (Real.pi / p)) :=
    div_pos (mul_pos (mul_pos (by norm_num) Real.pi_pos) (sub_pos.mpr hp))
      (mul_pos (pow_pos hp₀ _) (sine_pi_div_pos hp))
  unfold reflectionBenchmark
  exact div_pos (pow_pos base _) (mul_pos
    (Real.Gamma_pos_of_pos (by positivity)) (Real.Gamma_pos_of_pos (by positivity)))

theorem conjugate_ballVolumeFormula {p : ℝ} (hp : 1 < p) :
    ballVolumeFormula n p * ballVolumeFormula n (p / (p - 1)) = reflectionBenchmark n p := by
  simp only [ballVolumeFormula, reflectionBenchmark]
  rw [div_mul_div_comm, ← mul_pow, conjugate_gamma_numerator hp]

/-- The product of the volumes of the literal two closed coordinate
unit balls, for conjugate exponents. -/
theorem coordinate_unitBall_product {p : ℝ} (hp : 1 < p) :
    volume (coordinateUnitBall n p) * volume (coordinateUnitBall n (p / (p - 1))) =
      ENNReal.ofReal (reflectionBenchmark n p) := by
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq := conjugate_pos hp
  rw [volume_coordinateUnitBall hp₀, volume_coordinateUnitBall hq,
    ← ENNReal.ofReal_mul (ballVolumeFormula_pos hp₀).le, conjugate_ballVolumeFormula hp]

/-- The positive real version of the sharp comparison fixture. -/
theorem coordinate_unitBall_product_toReal {p : ℝ} (hp : 1 < p) :
    (volume (coordinateUnitBall n p)).toReal *
      (volume (coordinateUnitBall n (p / (p - 1)))).toReal = reflectionBenchmark n p := by
  rw [volume_coordinateUnitBall_toReal (zero_lt_one.trans hp),
    volume_coordinateUnitBall_toReal (conjugate_pos hp), conjugate_ballVolumeFormula hp]

/-- The same benchmark in the strict Euclidean sublevel convention of
the general determinant-volume argument. -/
theorem euclidean_openBall_product {p : ℝ} (hp : 1 < p) :
    let q := p / (p - 1)
    volume {x : EuclideanSpace ℝ (Fin n) | coordinateGauge p (WithLp.ofLp x) < 1} *
      volume {x : EuclideanSpace ℝ (Fin n) | coordinateGauge q (WithLp.ofLp x) < 1} =
        ENNReal.ofReal (reflectionBenchmark n p) := by
  intro q
  have hp₀ : 0 < p := zero_lt_one.trans hp
  have hq : 0 < q := conjugate_pos hp
  rw [volume_euclidean_strict hp₀, volume_euclidean_strict hq,
    ← ENNReal.ofReal_mul (ballVolumeFormula_pos hp₀).le, conjugate_ballVolumeFormula hp]

end
end KiwiLean.R192.CoordinateBallVolume
