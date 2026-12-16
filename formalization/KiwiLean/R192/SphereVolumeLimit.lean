import KiwiLean.R192.SphereGaugeApproximation
import KiwiLean.R192.AtomicClosedPolarVolume
import Mathlib.Topology.Instances.ENNReal.Lemmas

/-!
# R192 §5: primal and polar volumes converge together

Relative gauge error gives two actual homothetic inclusions. Polarity
reverses the inclusions and inverts their factors. The two Haar-volume
sandwiches then converge to the volumes of the original bodies.
-/

set_option autoImplicit false

open MeasureTheory Filter Set Matrix
open scoped ENNReal Topology InnerProductSpace Pointwise

namespace KiwiLean.R192.SphereVolumeLimit

open GaussianLaplaceMixture StablePrimalVolume SphereGaugeApproximation AtomicClosedPolarVolume

noncomputable section

variable {n : ℕ}

def sphereVolumeProduct (ν : Measure (Directions n)) (p : ℝ) : ℝ≥0∞ :=
  volume (sphereBody ν p) * volume (signedPolar (sphereBody ν p))

private theorem inner_directionVector (x : Euclidean n) (u : Directions n) :
    ⟪x, directionVector u⟫_ℝ = WithLp.ofLp x ⬝ᵥ u.val := by
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial, dotProduct_comm]
  rfl

/-- The norm of each direction is one, so the upper gauge bound only
costs the total mass of the direction measure. -/
theorem directionGauge_upper (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 0 ≤ p) (x : Euclidean n) :
    directionGauge ν p x ≤ ν.real Set.univ * ‖x‖ ^ p := by
  let _ : CompactSpace (Directions n) := compact_directions
  let k (u : Directions n) : ℝ := |WithLp.ofLp x ⬝ᵥ u.val| ^ p
  have c : Continuous (fun u : Directions n => directionVector u) :=
    (PiLp.continuous_toLp 2 (fun _ : Fin n => ℝ)).comp continuous_subtype_val
  have kcont : Continuous k := by
    unfold k
    simp_rw [← inner_directionVector]
    exact (continuous_const.inner c).abs.rpow_const (fun _ => Or.inr hp)
  have kint : Integrable k ν :=
    kcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  calc
    _ ≤ ∫ _ : Directions n, ‖x‖ ^ p ∂ν := by
      apply integral_mono kint (integrable_const _)
      intro u
      apply Real.rpow_le_rpow (abs_nonneg _) _ hp
      rw [← inner_directionVector]
      simpa only [norm_directionVector, mul_one] using abs_real_inner_le_norm x (directionVector u)
    _ = _ := by simp

private theorem closedBall_subset_body (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p : ℝ} (hp : 0 < p) :
    ∃ r : ℝ, 0 < r ∧ Metric.closedBall (0 : Euclidean n) r ⊆ sphereBody ν p := by
  let m := ν.real Set.univ
  have mn : 0 ≤ m := ENNReal.toReal_nonneg
  have hM : 0 < m + 1 := by linarith
  let r := (m+1)⁻¹ ^ (1 / p)
  have rpos : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr hM) _
  have rpow : r ^ p = (m+1)⁻¹ := by
    unfold r
    rw [← Real.rpow_mul (inv_nonneg.mpr hM.le), one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨r, rpos, fun x hx => ?_⟩
  have norm_le : ‖x‖ ≤ r := by simpa only [Metric.mem_closedBall, dist_zero_right] using hx
  change directionGauge ν p x ≤ 1
  calc
    _ ≤ m * ‖x‖ ^ p := directionGauge_upper ν hp.le x
    _ ≤ m * r ^ p :=
      mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) norm_le hp.le) mn
    _ ≤ 1 := by
      rw [rpow]
      exact (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
        (inv_nonneg.mpr hM.le)).trans_eq (mul_inv_cancel₀ hM.ne')

private theorem body_subset_closedBall (ν : Measure (Directions n)) {p δ : ℝ}
    (hp : 0 < p) (dpos : 0 < δ) (coercive : ∀ x, δ * ‖x‖ ^ p ≤ directionGauge ν p x) :
    ∃ r : ℝ, sphereBody ν p ⊆ Metric.closedBall (0 : Euclidean n) r := by
  let r := δ⁻¹ ^ (1 / p)
  have rpow : r ^ p = δ⁻¹ := by
    unfold r
    rw [← Real.rpow_mul (inv_nonneg.mpr dpos.le), one_div_mul_cancel hp.ne', Real.rpow_one]
  refine ⟨r, fun x hx => ?_⟩
  rw [Metric.mem_closedBall, dist_zero_right]
  apply (Real.rpow_le_rpow_iff (norm_nonneg _) (Real.rpow_nonneg (inv_nonneg.mpr dpos.le) _)
    hp).mp
  rw [rpow, ← mul_le_mul_iff_right₀ dpos, mul_inv_cancel₀ dpos.ne']
  exact (coercive x).trans hx

private theorem polar_subset_closedBall (K : Set (Euclidean n)) {r : ℝ} (hr : 0 < r)
    (inner : Metric.closedBall (0 : Euclidean n) r ⊆ K) :
    signedPolar K ⊆ Metric.closedBall 0 r⁻¹ := by
  intro y hy
  rw [Metric.mem_closedBall, dist_zero_right]
  by_cases hz : y = 0
  · simp [hz, hr.le]
  have hnorm : 0 < ‖y‖ := norm_pos_iff.mpr hz
  let x := (r / ‖y‖) • y
  have xball : x ∈ Metric.closedBall (0 : Euclidean n) r := by
    rw [Metric.mem_closedBall, dist_zero_right, show x = (r / ‖y‖) • y from rfl, norm_smul,
      Real.norm_eq_abs, abs_of_pos (div_pos hr hnorm), div_mul_cancel₀ _ hnorm.ne']
  have xy : ⟪x, y⟫_ℝ ≤ 1 := hy x (inner xball)
  rw [show x = (r / ‖y‖) • y from rfl, real_inner_smul_left,
    real_inner_self_eq_norm_mul_norm, ← mul_assoc, div_mul_cancel₀ _ hnorm.ne'] at xy
  rw [← mul_le_mul_iff_left₀ hr, inv_mul_cancel₀ hr.ne']
  simpa only [mul_comm ‖y‖ r] using xy

theorem sphereBody_volumes_finite (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    {p δ : ℝ} (hp : 0 < p) (dpos : 0 < δ)
    (coercive : ∀ x, δ * ‖x‖ ^ p ≤ directionGauge ν p x) :
    volume (sphereBody ν p) ≠ ∞ ∧ volume (signedPolar (sphereBody ν p)) ≠ ∞ := by
  obtain ⟨R, outer⟩ := body_subset_closedBall ν hp dpos coercive
  obtain ⟨r, hr, inner⟩ := closedBall_subset_body ν hp
  exact ⟨ne_top_of_le_ne_top ((isCompact_closedBall (0 : Euclidean n) R).measure_lt_top).ne
    (measure_mono outer),
    ne_top_of_le_ne_top ((isCompact_closedBall (0 : Euclidean n) r⁻¹).measure_lt_top).ne
      (measure_mono (polar_subset_closedBall _ hr inner))⟩

private theorem polar_antitone {K L : Set (Euclidean n)} (h : K ⊆ L) :
    signedPolar L ⊆ signedPolar K :=
  fun _ hy x hx => hy x (h hx)

private theorem polar_smul (K : Set (Euclidean n)) {r : ℝ} (hr : 0 < r) :
    signedPolar (r • K) = r⁻¹ • signedPolar K := by
  ext y
  constructor
  · intro hy
    refine ⟨r • y, ?_, ?_⟩
    · intro x hx
      have h := hy (r • x) ⟨x, hx, rfl⟩
      rwa [real_inner_smul_left, ← real_inner_smul_right] at h
    · change r⁻¹ • (r • y) = y
      rw [smul_smul, inv_mul_cancel₀ hr.ne', one_smul]
  · rintro ⟨z, hz, rfl⟩ x hx
    obtain ⟨w, hw, rfl⟩ := hx
    rw [real_inner_smul_left, real_inner_smul_right, ← mul_assoc, mul_inv_cancel₀ hr.ne', one_mul]
    exact hz w hw

private theorem dilation_pow {r p : ℝ} (hr : 0 < r) (hp : 0 < p) :
    (r⁻¹ ^ (1 / p)) ^ p = r⁻¹ := by
  rw [← Real.rpow_mul (inv_nonneg.mpr hr.le), one_div_mul_cancel hp.ne', Real.rpow_one]

theorem sphereBody_sandwich (ν μ : Measure (Directions n)) {p e : ℝ}
    (hp : 0 < p) (he : 0 ≤ e) (he₁ : e < 1)
    (lower : ∀ x, (1 - e) * directionGauge ν p x ≤ directionGauge μ p x)
    (upper : ∀ x, directionGauge μ p x ≤ (1 + e) * directionGauge ν p x) :
    ((1 + e)⁻¹ ^ (1 / p)) • sphereBody ν p ⊆ sphereBody μ p ∧
      sphereBody μ p ⊆ ((1 - e)⁻¹ ^ (1 / p)) • sphereBody ν p := by
  let l := (1 + e)⁻¹ ^ (1 / p)
  let r := (1 - e)⁻¹ ^ (1 / p)
  have a : 0 < 1 + e := by linarith
  have b : 0 < 1 - e := sub_pos.mpr he₁
  have lp : 0 < l := Real.rpow_pos_of_pos (inv_pos.mpr a) _
  have rp : 0 < r := Real.rpow_pos_of_pos (inv_pos.mpr b) _
  have leq : l ^ p = (1 + e)⁻¹ := dilation_pow a hp
  have req : r ^ p = (1 - e)⁻¹ := dilation_pow b hp
  constructor
  · rintro _ ⟨x, hx, rfl⟩
    change directionGauge μ p (l • x) ≤ 1
    rw [directionGauge_smul μ p l lp, leq]
    refine (mul_le_mul_of_nonneg_left (upper x) (inv_nonneg.mpr a.le)).trans ?_
    rwa [← mul_assoc, inv_mul_cancel₀ a.ne', one_mul]
  · intro x hx
    refine ⟨r⁻¹ • x, ?_, ?_⟩
    · change directionGauge ν p (r⁻¹ • x) ≤ 1
      rw [directionGauge_smul ν p r⁻¹ (inv_pos.mpr rp), Real.inv_rpow rp.le, req, inv_inv]
      exact (lower x).trans hx
    · change r • (r⁻¹ • x) = x
      rw [smul_smul, mul_inv_cancel₀ rp.ne', one_smul]

private theorem volume_dilate_tendsto (K : Set (Euclidean n)) (finite : volume K ≠ ∞)
    (a : ℕ → ℝ) (nonneg : ∀ j, 0 ≤ a j) (limit : Tendsto a atTop (𝓝 1)) :
    Tendsto (fun j => volume (a j • K)) atTop (𝓝 (volume K)) := by
  have h (j : ℕ) : volume (a j • K) =
      ENNReal.ofReal (a j ^ n) * volume K := by
    rw [Measure.addHaar_smul_of_nonneg volume (nonneg j), finrank_euclideanSpace, Fintype.card_fin]
  have ha : Tendsto (fun j => ENNReal.ofReal (a j ^ n)) atTop (𝓝 1) := by
    simpa only [one_pow, ENNReal.ofReal_one] using (ENNReal.tendsto_ofReal (limit.pow n))
  have prod := ENNReal.Tendsto.mul ha (Or.inr finite)
    (tendsto_const_nhds (x := volume K)) (Or.inr ENNReal.one_ne_top)
  have funcs : (fun j => volume (a j • K)) =
      (fun j => ENNReal.ofReal (a j ^ n) * volume K) := funext h
  rw [funcs]
  simpa only [one_mul] using prod

/-- Both volumes obey genuine multiplicative sandwiches. This works
for any approximant measures with relative gauge error tending to zero;
the Borel quantizations provide those inequalities by coercivity. -/
theorem sphereVolumeProduct_tendsto (ν : Measure (Directions n)) [IsFiniteMeasure ν]
    (μ : ℕ → Measure (Directions n)) {p δ : ℝ} (hp : 0 < p) (dpos : 0 < δ)
    (coercive : ∀ x, δ * ‖x‖ ^ p ≤ directionGauge ν p x)
    (e : ℕ → ℝ) (en : ∀ j, 0 ≤ e j) (e₁ : ∀ j, e j < 1)
    (et : Tendsto e atTop (𝓝 0))
    (diff : ∀ j x, |directionGauge (μ j) p x - directionGauge ν p x| ≤
      (e j * δ) * ‖x‖ ^ p) :
    Tendsto (fun j => sphereVolumeProduct (μ j) p) atTop (𝓝 (sphereVolumeProduct ν p)) := by
  let K := sphereBody ν p
  let L := signedPolar K
  let a (j : ℕ) := (1 + e j)⁻¹ ^ (1 / p)
  let b (j : ℕ) := (1 - e j)⁻¹ ^ (1 / p)
  have ap (j : ℕ) : 0 < a j := Real.rpow_pos_of_pos (inv_pos.mpr (by linarith [en j])) _
  have bp (j : ℕ) : 0 < b j := Real.rpow_pos_of_pos (inv_pos.mpr (sub_pos.mpr (e₁ j))) _
  have atOne : Tendsto a atTop (𝓝 1) := by
    have t := ((tendsto_const_nhds (x := (1 : ℝ))).add et).inv₀ (by simp)
    simpa only [add_zero, inv_one, Real.one_rpow] using t.rpow_const
      (Or.inl (by norm_num : ((1 : ℝ) + 0)⁻¹ ≠ 0))
  have btOne : Tendsto b atTop (𝓝 1) := by
    have t := ((tendsto_const_nhds (x := (1 : ℝ))).sub et).inv₀ (by simp)
    simpa only [sub_zero, inv_one, Real.one_rpow] using t.rpow_const
      (Or.inl (by norm_num : ((1 : ℝ) - 0)⁻¹ ≠ 0))
  have bounds (j : ℕ) : a j • K ⊆ sphereBody (μ j) p ∧ sphereBody (μ j) p ⊆ b j • K := by
    apply sphereBody_sandwich ν (μ j) hp (en j) (e₁ j)
    · intro x
      have h := (abs_le.mp (diff j x)).1
      have h' := mul_le_mul_of_nonneg_left (coercive x) (en j)
      rw [← mul_assoc] at h'
      nlinarith
    · intro x
      have h := (abs_le.mp (diff j x)).2
      have h' := mul_le_mul_of_nonneg_left (coercive x) (en j)
      rw [← mul_assoc] at h'
      nlinarith
  obtain ⟨Kfinite, Lfinite⟩ := sphereBody_volumes_finite ν hp dpos coercive
  have primal : Tendsto (fun j => volume (sphereBody (μ j) p)) atTop (𝓝 (volume K)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (volume_dilate_tendsto K Kfinite a (fun j => (ap j).le) atOne)
      (volume_dilate_tendsto K Kfinite b (fun j => (bp j).le) btOne)
      (fun j => measure_mono (bounds j).1) (fun j => measure_mono (bounds j).2)
  have pa (j : ℕ) : signedPolar (sphereBody (μ j) p) ⊆ (a j)⁻¹ • L := by
    rw [← polar_smul K (ap j)]
    exact polar_antitone (bounds j).1
  have pb (j : ℕ) : (b j)⁻¹ • L ⊆ signedPolar (sphereBody (μ j) p) := by
    rw [← polar_smul K (bp j)]
    exact polar_antitone (bounds j).2
  have dual : Tendsto (fun j => volume (signedPolar (sphereBody (μ j) p))) atTop (𝓝 (volume L)) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le
      (volume_dilate_tendsto L Lfinite (fun j => (b j)⁻¹) (fun j => inv_nonneg.mpr (bp j).le)
        (by simpa only [inv_one] using btOne.inv₀ one_ne_zero))
      (volume_dilate_tendsto L Lfinite (fun j => (a j)⁻¹) (fun j => inv_nonneg.mpr (ap j).le)
        (by simpa only [inv_one] using atOne.inv₀ one_ne_zero))
      (fun j => measure_mono (pb j)) (fun j => measure_mono (pa j))
  exact (ENNReal.tendsto_mul (Or.inr Lfinite) (Or.inr Kfinite)).comp
    (primal.prodMk_nhds dual)

end
end KiwiLean.R192.SphereVolumeLimit
