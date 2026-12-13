import KiwiLean.P5e.SpectralHomogeneous

/-! Consistent global extension of a dyadic profile defined on a unit ball. -/
namespace KiwiLean.P5e.Cone.Mellin
open Set Metric Real
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

omit [NormedSpace ℝ E] in
private theorem prefix_exists (x : E) : ∃ n : ℕ, ‖x‖ < (2:ℝ)^n :=
  pow_unbounded_of_one_lt ‖x‖ (by norm_num)

def scaledProfile (H : E → ℝ) (r : ℝ) (n : ℕ) (x : E) : ℝ :=
  (r^n)⁻¹ * H (((2:ℝ)^n)⁻¹ • x)

def extendProfile (H : E → ℝ) (r : ℝ) (x : E) : ℝ :=
  scaledProfile H r (Classical.choose (prefix_exists x)) x

private theorem scale_mem {x : E} {n : ℕ} (h : ‖x‖ ≤ (2:ℝ)^n) :
    ((2:ℝ)^n)⁻¹ • x ∈ closedBall (0:E) 1 := by
  rw [mem_closedBall,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
  exact (inv_mul_le_iff₀ (by positivity)).mpr (by simpa using h)

private theorem scaled_succ {H : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x)
    {x : E} {n : ℕ} (hx : ‖x‖ ≤ (2:ℝ)^n) :
    scaledProfile H r (n+1) x = scaledProfile H r n x := by
  unfold scaledProfile
  have he : (((2:ℝ)^(n+1))⁻¹ • x) = (2:ℝ)⁻¹ • (((2:ℝ)^n)⁻¹ • x) := by
    rw [pow_succ,smul_smul,mul_inv_rev]
  rw [he,hd _ (scale_mem hx),pow_succ]
  field_simp

private theorem scaled_eq_of_le {H : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x)
    {x : E} {m n : ℕ} (hmn : m ≤ n) (hx : ‖x‖ ≤ (2:ℝ)^m) :
    scaledProfile H r n x = scaledProfile H r m x := by
  induction n, hmn using Nat.le_induction with
  | base => rfl
  | succ k hk ih =>
      rw [scaled_succ hr hd (hx.trans (pow_le_pow_right₀ (by norm_num) hk)),ih]

theorem extend_eq_scaled {H : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x)
    {x : E} {n : ℕ} (hx : ‖x‖ ≤ (2:ℝ)^n) :
    extendProfile H r x = scaledProfile H r n x := by
  let m := Classical.choose (prefix_exists x)
  have hm : ‖x‖ ≤ (2:ℝ)^m := (Classical.choose_spec (prefix_exists x)).le
  change scaledProfile H r m x = scaledProfile H r n x
  rcases le_total m n with h|h
  · exact (scaled_eq_of_le hr hd h hm).symm
  · exact scaled_eq_of_le hr hd h hx

theorem extend_continuous {H : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x)
    (hc : ContinuousOn H (closedBall (0:E) 1)) : Continuous (extendProfile H r) := by
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨n,hn⟩ := prefix_exists x
  let T (y : E) := ((2:ℝ)^n)⁻¹ • y
  have hT : Continuous T := by unfold T; fun_prop
  have he : ∀ᶠ y in nhds x, ‖y‖ < (2:ℝ)^n :=
    continuous_norm.continuousAt (gt_mem_nhds hn)
  have hmem : T x ∈ ball (0:E) 1 := by
    unfold T
    rw [mem_ball,dist_zero_right,norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (inv_mul_lt_iff₀ (by positivity)).mpr (by simpa using hn)
  have hA : ContinuousAt (fun y ↦ H (T y)) x :=
    (hc.continuousAt (closedBall_mem_nhds_of_mem hmem)).comp hT.continuousAt
  have hP : ContinuousAt (scaledProfile H r n) x := continuousAt_const.mul hA
  exact hP.congr (he.mono (fun _ hy ↦ (extend_eq_scaled hr hd hy.le).symm))

theorem extend_dyadic {H : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x)
    (x : E) : extendProfile H r ((2:ℝ) • x) = r⁻¹ * extendProfile H r x := by
  obtain ⟨n,hn⟩ := prefix_exists x
  have h2 : ‖(2:ℝ) • x‖ ≤ (2:ℝ)^(n+1) := by
    rw [norm_smul,show ‖(2:ℝ)‖ = 2 by norm_num,pow_succ,mul_comm (2:ℝ)]
    exact mul_le_mul_of_nonneg_right hn.le (by norm_num)
  rw [extend_eq_scaled hr hd h2,extend_eq_scaled hr hd hn.le]
  unfold scaledProfile
  have h : ((2:ℝ)^(n+1))⁻¹ • (2:ℝ) • x = ((2:ℝ)^n)⁻¹ • x := by
    rw [smul_smul,pow_succ]
    congr 1
    field_simp
  rw [h,pow_succ]
  field_simp

theorem extend_pos {H : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x)
    {x : E} (hp : ∀ u : ℝ, 0 < u → u • x ∈ closedBall (0:E) 1 → 0 < H (u • x)) :
    0 < extendProfile H r x := by
  obtain ⟨n,hn⟩ := prefix_exists x
  rw [extend_eq_scaled hr hd hn.le, scaledProfile]
  exact mul_pos (by positivity) (hp _ (by positivity) (scale_mem hn.le))

open MeasureTheory in
/-- The extension preserves a compactly supported mean law by taking one
common scale for the centre and the averaging measure. -/
theorem extend_mean [MeasurableSpace E] {H : E → ℝ} {r : ℝ} (hr : 0 < r)
    (hd : ∀ x ∈ closedBall (0:E) 1, H ((2:ℝ)⁻¹ • x) = r * H x)
    (μ : Measure E) {K : Set E} (hK : IsCompact K) (hμ : ∀ᵐ z ∂μ, z ∈ K) (x : E)
    (hm : ∀ n : ℕ, ‖x‖ < (2:ℝ)^n → (∀ z ∈ K, ‖z‖ < (2:ℝ)^n) →
      (∫ z, H (((2:ℝ)^n)⁻¹ • z) ∂μ) = H (((2:ℝ)^n)⁻¹ • x)) :
    (∫ z, extendProfile H r z ∂μ) = extendProfile H r x := by
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn (f := id) continuous_id.continuousOn
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (max M ‖x‖) (by norm_num : (1:ℝ) < 2)
  have hx : ‖x‖ < (2:ℝ)^n := (le_max_right M ‖x‖).trans_lt hn
  have hz (z : E) (hz : z ∈ K) : ‖z‖ < (2:ℝ)^n :=
    ((hM z hz).trans (le_max_left M ‖x‖)).trans_lt hn
  rw [extend_eq_scaled hr hd hx.le]
  calc
    (∫ z, extendProfile H r z ∂μ) = ∫ z, scaledProfile H r n z ∂μ :=
      integral_congr_ae (hμ.mono (fun z hz' ↦ extend_eq_scaled hr hd (hz z hz').le))
    _ = scaledProfile H r n x := by
      unfold scaledProfile
      rw [integral_const_mul, hm n hx hz]

#print axioms extend_mean
#print axioms extend_pos
#print axioms extend_eq_scaled
#print axioms extend_continuous
#print axioms extend_dyadic
end
end KiwiLean.P5e.Cone.Mellin
