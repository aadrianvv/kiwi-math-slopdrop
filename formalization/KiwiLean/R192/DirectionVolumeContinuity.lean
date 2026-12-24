module

public import KiwiLean.R192.HomogeneousVolumeIntegral
public import Mathlib.Analysis.InnerProductSpace.Basic
public import Mathlib.Topology.MetricSpace.Pseudo.Basic

@[expose] public section

/-! # R192 §5: radial convergence and the signed polar

The nonzero positive homogeneous limit gauge has a uniform lower bound
on the sphere. An arbitrarily small uniform error then gives a common
two-sided dilation of the primal bodies and of their actual polars.
-/

namespace KiwiLean.R192.DirectionVolumeContinuity

open MeasureTheory Module Set Filter Metric
open scoped InnerProductSpace Pointwise ENNReal Topology
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Norm powers in the manuscript, with the same homogeneity degree
before and after quantizing the direction measure. -/
def PowerHomogeneous (p : ℝ) (F : E → ℝ) : Prop :=
  ∀ c : ℝ, ∀ x : E, 0 < c → F (c • x) = c ^ p * F x

def powerBall (F : E → ℝ) : Set E := {x | F x ≤ 1}

/-- The manuscript polar, with the signed real pairing and unit bound. -/
def signedPolar (K : Set E) : Set E := {y | ∀ x ∈ K, ⟪x, y⟫_ℝ ≤ 1}

theorem signedPolar_antitone : Antitone (signedPolar (E := E)) :=
  fun _ _ h _ hy x hx => hy x (h hx)

/-- Under a positive dilation the true polar scales with the reciprocal. -/
theorem signedPolar_dilate (K : Set E) {r : ℝ} (hr : 0 < r) :
    signedPolar (r • K) = r⁻¹ • signedPolar K := by
  ext y
  constructor
  · intro hy
    refine ⟨r • y, ?_, ?_⟩
    · intro x hx
      rw [real_inner_smul_right, ← real_inner_smul_left]
      exact hy (r • x) ⟨x, hx, rfl⟩
    · change r⁻¹ • (r • y) = y
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rintro ⟨y, hy, rfl⟩ x ⟨z, hz, rfl⟩
    change ⟪r • z, r⁻¹ • y⟫_ℝ ≤ 1
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    exact hy z hz

theorem signedPolar_squeeze {K L : Set E} {r : ℝ} (hr : 0 < r)
    (h : r⁻¹ • K ⊆ L ∧ L ⊆ r • K) :
    r⁻¹ • signedPolar K ⊆ signedPolar L ∧ signedPolar L ⊆ r • signedPolar K := by
  have left := signedPolar_antitone h.2
  have right := signedPolar_antitone h.1
  rw [signedPolar_dilate K hr] at left
  rw [signedPolar_dilate K (inv_pos.mpr hr), inv_inv] at right
  exact ⟨left, right⟩

private theorem homogeneous_value_zero {p : ℝ} (hp : 0 < p) {F : E → ℝ}
    (hF : PowerHomogeneous p F) : F 0 = 0 := by
  have h := hF 2 (0 : E) (by norm_num)
  rw [smul_zero] at h
  have factor : ((2 : ℝ) ^ p - 1) * F 0 = 0 := by linarith only [h]
  exact (mul_eq_zero.mp factor).resolve_left (sub_pos.mpr (Real.one_lt_rpow (by norm_num) hp)).ne'

private theorem normalize_mem_sphere {x : E} (hx : x ≠ 0) :
    ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
  have hn := norm_pos_iff.mpr hx
  rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr hn), inv_mul_cancel₀ hn.ne']

private theorem value_eq_radial {p : ℝ} {F : E → ℝ} (hF : PowerHomogeneous p F)
    {x : E} (hx : x ≠ 0) : F x = ‖x‖ ^ p * F (‖x‖⁻¹ • x) := by
  have hn := norm_pos_iff.mpr hx
  rw [← hF ‖x‖ (‖x‖⁻¹ • x) hn, smul_smul, mul_inv_cancel₀ hn.ne', one_smul]

private theorem ball_squeeze_of_relative {p : ℝ} {F G : E → ℝ}
    (hF : PowerHomogeneous p F) {r : ℝ} (hr : 0 < r)
    (compare : ∀ x, (r ^ p)⁻¹ * F x ≤ G x ∧ G x ≤ r ^ p * F x) :
    r⁻¹ • powerBall F ⊆ powerBall G ∧ powerBall G ⊆ r • powerBall F := by
  have rp : 0 < r ^ p := Real.rpow_pos_of_pos hr p
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    change G (r⁻¹ • x) ≤ 1
    calc
      _ ≤ r ^ p * F (r⁻¹ • x) := (compare _).2
      _ = F x := by
        rw [hF _ _ (inv_pos.mpr hr), Real.inv_rpow hr.le, ← mul_assoc, mul_inv_cancel₀ rp.ne', one_mul]
      _ ≤ 1 := hx
  · intro x hx
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · change F (r⁻¹ • x) ≤ 1
      rw [hF _ _ (inv_pos.mpr hr), Real.inv_rpow hr.le]
      exact (compare x).1.trans hx
    · change r • (r⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ hr.ne', one_smul]

/-- The actual spherical uniform convergence supplies a common primal
and polar dilation bracket for every factor r > 1. -/
theorem eventually_powerBall_and_polar_squeeze {ι : Type*} {l : Filter ι} {p : ℝ}
    (hp : 0 < p) (F : E → ℝ) (G : ι → E → ℝ) (hF : PowerHomogeneous p F)
    (hG : ∀ i, PowerHomogeneous p (G i))
    {m : ℝ} (hm : 0 < m) (floor : ∀ x ∈ sphere (0 : E) 1, m ≤ F x)
    (uniform : TendstoUniformlyOn G F l (sphere (0 : E) 1))
    {r : ℝ} (hr : 1 < r) :
    ∀ᶠ j in l,
      (r⁻¹ • powerBall F ⊆ powerBall (G j) ∧ powerBall (G j) ⊆ r • powerBall F) ∧
      (r⁻¹ • signedPolar (powerBall F) ⊆ signedPolar (powerBall (G j)) ∧
        signedPolar (powerBall (G j)) ⊆ r • signedPolar (powerBall F)) := by
  let c := r ^ p
  have hc : 1 < c := Real.one_lt_rpow hr hp
  have hi : c⁻¹ < 1 := inv_lt_one_of_one_lt₀ hc
  let ε := m * min (1 - c⁻¹) (c - 1)
  have hε : 0 < ε := mul_pos hm (lt_min (sub_pos.mpr hi) (sub_pos.mpr hc))
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform ε hε] with j error
  have onSphere (x : E) (hx : x ∈ sphere (0 : E) 1) :
      c⁻¹ * F x ≤ G j x ∧ G j x ≤ c * F x := by
    have he := error x hx
    rw [Real.dist_eq] at he
    have lbound : ε ≤ (1 - c⁻¹) * F x := by
      calc
        _ ≤ m * (1 - c⁻¹) := mul_le_mul_of_nonneg_left (min_le_left _ _) hm.le
        _ = (1 - c⁻¹) * m := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (floor x hx) (sub_nonneg.mpr hi.le)
    have ubound : ε ≤ (c - 1) * F x := by
      calc
        _ ≤ m * (c - 1) := mul_le_mul_of_nonneg_left (min_le_right _ _) hm.le
        _ = (c - 1) * m := mul_comm _ _
        _ ≤ _ := mul_le_mul_of_nonneg_left (floor x hx) (sub_nonneg.mpr hc.le)
    exact ⟨by linarith only [(abs_lt.mp he).2, lbound],
      by linarith only [(abs_lt.mp he).1, ubound]⟩
  have compare (x : E) : c⁻¹ * F x ≤ G j x ∧ G j x ≤ c * F x := by
    by_cases hx : x = 0
    · subst x
      simp only [homogeneous_value_zero hp hF, homogeneous_value_zero hp (hG j), mul_zero, le_refl, and_self]
    · have normalized := onSphere (‖x‖⁻¹ • x) (normalize_mem_sphere hx)
      have nonneg : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg (norm_nonneg x) p
      rw [value_eq_radial hF hx, value_eq_radial (hG j) hx]
      constructor
      · rw [mul_left_comm c⁻¹]
        exact mul_le_mul_of_nonneg_left normalized.1 nonneg
      · rw [mul_left_comm c]
        exact mul_le_mul_of_nonneg_left normalized.2 nonneg
  have primal := ball_squeeze_of_relative hF (zero_lt_one.trans hr) compare
  exact ⟨primal, signedPolar_squeeze (zero_lt_one.trans hr) primal⟩

/-- A continuous positive norm power on the compact unit sphere
has a uniform positive floor. -/
theorem sphere_floor [FiniteDimensional ℝ E] (F : E → ℝ) (hCont : Continuous F)
    (positive : ∀ x ∈ sphere (0 : E) 1, 0 < F x) :
    ∃ m : ℝ, 0 < m ∧ ∀ x ∈ sphere (0 : E) 1, m ≤ F x :=
  (isCompact_sphere (0 : E) 1).exists_forall_le' hCont.continuousOn positive

/-- The approximants eventually remain positive on the whole sphere,
as asserted immediately before the volume limit in §5. -/
theorem eventually_positive_of_uniform_sphere [FiniteDimensional ℝ E] {ι : Type*} {l : Filter ι}
    (F : E → ℝ) (G : ι → E → ℝ) (hCont : Continuous F)
    (positive : ∀ x ∈ sphere (0 : E) 1, 0 < F x)
    (uniform : TendstoUniformlyOn G F l (sphere (0 : E) 1)) :
    ∀ᶠ j in l, ∀ x ∈ sphere (0 : E) 1, 0 < G j x := by
  obtain ⟨m, hm, floor⟩ := sphere_floor F hCont positive
  filter_upwards [Metric.tendstoUniformlyOn_iff.mp uniform (m / 2) (half_pos hm)] with j error
  intro x hx
  have he := error x hx
  rw [Real.dist_eq] at he
  linarith only [hm, floor x hx, (abs_lt.mp he).2]

private theorem powerBall_outer_radius {p : ℝ} (hp : 0 < p) {F : E → ℝ}
    (hF : PowerHomogeneous p F) {m : ℝ} (hm : 0 < m)
    (floor : ∀ x ∈ sphere (0 : E) 1, m ≤ F x) :
    ∃ R : ℝ, powerBall F ⊆ closedBall (0 : E) R := by
  let R := (1 / m) ^ (1 / p)
  have hR : 0 < R := Real.rpow_pos_of_pos (one_div_pos.mpr hm) _
  have power : R ^ p = 1 / m := by
    rw [show R = (1 / m) ^ (1 / p) from rfl, ← Real.rpow_mul (one_div_nonneg.mpr hm.le),
      one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨R, ?_⟩
  intro x hx
  have hx' : F x ≤ 1 := hx
  rw [mem_closedBall, dist_zero_right]
  by_cases zero : x = 0
  · simp [zero, hR.le]
  · have hnorm : 0 ≤ ‖x‖ ^ p := Real.rpow_nonneg (norm_nonneg _) _
    have minor : ‖x‖ ^ p * m ≤ 1 := by
      rw [value_eq_radial hF zero] at hx'
      exact (mul_le_mul_of_nonneg_left (floor _ (normalize_mem_sphere zero)) hnorm).trans hx'
    apply (Real.rpow_le_rpow_iff (norm_nonneg _) hR.le hp).mp
    rw [power]
    exact (le_div_iff₀ hm).mpr minor

private theorem powerBall_inner_radius {p : ℝ} (hp : 0 < p) {F : E → ℝ}
    (hF : PowerHomogeneous p F) (hCont : Continuous F) :
    ∃ r > 0, closedBall (0 : E) r ⊆ powerBall F := by
  obtain ⟨δ, hδ, near⟩ := Metric.continuousAt_iff.mp (hCont.continuousAt (x := (0 : E))) 1 zero_lt_one
  refine ⟨δ / 2, half_pos hδ, ?_⟩
  intro x hx
  have close : dist x (0 : E) < δ := hx.trans_lt (half_lt_self hδ)
  have image := near close
  rw [Real.dist_eq, homogeneous_value_zero hp hF, sub_zero] at image
  exact (le_abs_self _).trans (le_of_lt image)

private theorem signedPolar_outer_radius {K : Set E} {r : ℝ} (hr : 0 < r)
    (contains : closedBall (0 : E) r ⊆ K) :
    signedPolar K ⊆ closedBall (0 : E) r⁻¹ := by
  intro y hy
  rw [mem_closedBall, dist_zero_right]
  by_cases zero : y = 0
  · simp [zero, (inv_pos.mpr hr).le]
  · have hn := norm_pos_iff.mpr zero
    let x := (r / ‖y‖) • y
    have inside : x ∈ closedBall (0 : E) r := by
      rw [mem_closedBall, dist_zero_right, show x = (r / ‖y‖) • y from rfl, norm_smul,
        Real.norm_eq_abs, abs_of_pos (div_pos hr hn), div_mul_cancel₀ _ hn.ne']
    have test := hy x (contains inside)
    change ⟪(r / ‖y‖) • y, y⟫_ℝ ≤ 1 at test
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq, pow_two,
      ← mul_assoc, div_mul_cancel₀ _ hn.ne', mul_comm r ‖y‖] at test
    rw [← one_div]
    exact (le_div_iff₀ hr).mpr test

section Volume

variable [FiniteDimensional ℝ E] [MeasureSpace E] [BorelSpace E]
  [Measure.IsAddHaarMeasure (volume : Measure E)]

omit [BorelSpace E] in
/-- The primal and the actual signed polar are both finite in the
Lebesgue normalization used throughout the manuscript. -/
theorem powerBall_and_polar_volume_ne_top {p : ℝ} (hp : 0 < p) (F : E → ℝ)
    (hF : PowerHomogeneous p F) (hCont : Continuous F)
    (positive : ∀ x ∈ sphere (0 : E) 1, 0 < F x) :
    volume (powerBall F) ≠ ⊤ ∧ volume (signedPolar (powerBall F)) ≠ ⊤ := by
  obtain ⟨m, hm, floor⟩ := sphere_floor F hCont positive
  obtain ⟨R, bounded⟩ := powerBall_outer_radius hp hF hm floor
  obtain ⟨r, hr, inside⟩ := powerBall_inner_radius hp hF hCont
  exact ⟨((measure_mono bounded).trans_lt measure_closedBall_lt_top).ne,
    ((measure_mono (signedPolar_outer_radius hr inside)).trans_lt measure_closedBall_lt_top).ne⟩

/-- A general volume squeeze for actual Haar measure, without invoking
continuity of volume for arbitrary Hausdorff-converging nonconvex sets. -/
theorem tendsto_real_volume_of_dilation {ι : Type*} {l : Filter ι}
    (K : Set E) (L : ι → Set E) (finite : volume K ≠ ⊤)
    (squeeze : ∀ r : ℝ, 1 < r → ∀ᶠ j in l, r⁻¹ • K ⊆ L j ∧ L j ⊆ r • K) :
    Tendsto (fun j => (volume (L j)).toReal) l (𝓝 (volume K).toReal) := by
  let d := finrank ℝ E
  let V := (volume K).toReal
  have estimate (r : ℝ) (hr : 1 < r) (j : ι) (bracket : r⁻¹ • K ⊆ L j ∧ L j ⊆ r • K) :
      (r⁻¹) ^ d * V ≤ (volume (L j)).toReal ∧ (volume (L j)).toReal ≤ r ^ d * V := by
    have hr₀ := zero_lt_one.trans hr
    have up := measure_mono (μ := (volume : Measure E)) bracket.2
    rw [Measure.addHaar_smul_of_nonneg volume hr₀.le K] at up
    have bound : ENNReal.ofReal (r ^ d) * volume K ≠ ⊤ :=
      ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite
    have approxFinite := ne_top_of_le_ne_top bound up
    have low := measure_mono (μ := (volume : Measure E)) bracket.1
    rw [Measure.addHaar_smul_of_nonneg volume (inv_nonneg.mpr hr₀.le) K] at low
    constructor
    · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg (inv_nonneg.mpr hr₀.le) _)]
        using ENNReal.toReal_mono approxFinite low
    · simpa only [ENNReal.toReal_mul, ENNReal.toReal_ofReal (pow_nonneg hr₀.le _)]
        using ENNReal.toReal_mono bound up
  have lowerLimit : Tendsto (fun r : ℝ => (r⁻¹) ^ d * V) (𝓝[>] (1 : ℝ)) (𝓝 V) := by
    have inversion : ContinuousAt (fun r : ℝ => r⁻¹) (1 : ℝ) := continuousAt_inv₀ one_ne_zero
    have atOne : ContinuousAt (fun r : ℝ => (r⁻¹) ^ d * V) (1 : ℝ) :=
      (inversion.pow d).mul continuousAt_const
    simpa only [inv_one, one_pow, one_mul] using atOne.tendsto.mono_left nhdsWithin_le_nhds
  have upperLimit : Tendsto (fun r : ℝ => r ^ d * V) (𝓝[>] (1 : ℝ)) (𝓝 V) := by
    have atOne : ContinuousAt (fun r : ℝ => r ^ d * V) (1 : ℝ) :=
      (continuousAt_id.pow d).mul continuousAt_const
    simpa only [one_pow, one_mul] using atOne.tendsto.mono_left nhdsWithin_le_nhds
  have right : ∀ᶠ r in 𝓝[>] (1 : ℝ), 1 < r :=
    (self_mem_nhdsWithin : Ioi (1 : ℝ) ∈ 𝓝[>] (1 : ℝ))
  refine tendsto_order.2 ⟨?_, ?_⟩
  · intro b hb
    obtain ⟨r, hr, hlow⟩ := (right.and (lowerLimit.eventually (lt_mem_nhds hb))).exists
    filter_upwards [squeeze r hr] with j hj
    exact hlow.trans_le (estimate r hr j hj).1
  · intro b hb
    obtain ⟨r, hr, hup⟩ := (right.and (upperLimit.eventually (gt_mem_nhds hb))).exists
    filter_upwards [squeeze r hr] with j hj
    exact (estimate r hr j hj).2.trans_lt hup

/-- Real-volume product convergence in the exact hypotheses of the
deterministic step of R192 §5. -/
theorem tendsto_real_volume_product_of_uniform_sphere {ι : Type*} {l : Filter ι} {p : ℝ}
    (hp : 0 < p) (F : E → ℝ) (G : ι → E → ℝ)
    (hF : PowerHomogeneous p F) (hG : ∀ j, PowerHomogeneous p (G j))
    (hCont : Continuous F) (positive : ∀ x ∈ sphere (0 : E) 1, 0 < F x)
    (uniform : TendstoUniformlyOn G F l (sphere (0 : E) 1)) :
    Tendsto (fun j => (volume (powerBall (G j))).toReal * (volume (signedPolar (powerBall (G j)))).toReal)
      l (𝓝 ((volume (powerBall F)).toReal * (volume (signedPolar (powerBall F))).toReal)) := by
  obtain ⟨m, hm, floor⟩ := sphere_floor F hCont positive
  have fin := powerBall_and_polar_volume_ne_top hp F hF hCont positive
  have approximate r hr := eventually_powerBall_and_polar_squeeze hp F G hF hG hm floor uniform (r := r) hr
  have primal := tendsto_real_volume_of_dilation (powerBall F) (fun j => powerBall (G j)) fin.1
    (fun r hr => (approximate r hr).mono (fun _ h => h.1))
  have dual := tendsto_real_volume_of_dilation (signedPolar (powerBall F))
    (fun j => signedPolar (powerBall (G j))) fin.2
    (fun r hr => (approximate r hr).mono (fun _ h => h.2))
  exact primal.mul dual

private theorem finite_of_dilate_enclosure {K L : Set E} (finite : volume K ≠ ⊤)
    {r : ℝ} (hr : 0 ≤ r) (enclosure : L ⊆ r • K) : volume L ≠ ⊤ := by
  have h := measure_mono (μ := (volume : Measure E)) enclosure
  rw [Measure.addHaar_smul_of_nonneg volume hr] at h
  exact ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top finite) h

/-- Lebesgue-volume product convergence, still for the closed body and
its actual signed polar. This is the deterministic limit used before
any Fatou argument on the random matrices. -/
theorem tendsto_volume_product_of_uniform_sphere {ι : Type*} {l : Filter ι} {p : ℝ}
    (hp : 0 < p) (F : E → ℝ) (G : ι → E → ℝ)
    (hF : PowerHomogeneous p F) (hG : ∀ j, PowerHomogeneous p (G j))
    (hCont : Continuous F) (positive : ∀ x ∈ sphere (0 : E) 1, 0 < F x)
    (uniform : TendstoUniformlyOn G F l (sphere (0 : E) 1)) :
    Tendsto (fun j => volume (powerBall (G j)) * volume (signedPolar (powerBall (G j))))
      l (𝓝 (volume (powerBall F) * volume (signedPolar (powerBall F)))) := by
  obtain ⟨m, hm, floor⟩ := sphere_floor F hCont positive
  have fin := powerBall_and_polar_volume_ne_top hp F hF hCont positive
  have realLimit := tendsto_real_volume_product_of_uniform_sphere hp F G hF hG hCont positive uniform
  have ennLimit := (ENNReal.continuous_ofReal.tendsto _).comp realLimit
  have atLimit : ENNReal.ofReal ((volume (powerBall F)).toReal * (volume (signedPolar (powerBall F))).toReal) =
      volume (powerBall F) * volume (signedPolar (powerBall F)) := by
    rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top fin.1 fin.2)]
  rw [atLimit] at ennLimit
  apply ennLimit.congr'
  have bracket := eventually_powerBall_and_polar_squeeze hp F G hF hG hm floor uniform
    (r := 2) (by norm_num)
  filter_upwards [bracket] with j bound
  have finitePrimal := finite_of_dilate_enclosure fin.1 (by norm_num) bound.1.2
  have finitePolar := finite_of_dilate_enclosure fin.2 (by norm_num) bound.2.2
  change ENNReal.ofReal ((volume (powerBall (G j))).toReal * (volume (signedPolar (powerBall (G j)))).toReal) = _
  rw [← ENNReal.toReal_mul, ENNReal.ofReal_toReal (ENNReal.mul_ne_top finitePrimal finitePolar)]

end Volume
end
end KiwiLean.R192.DirectionVolumeContinuity
