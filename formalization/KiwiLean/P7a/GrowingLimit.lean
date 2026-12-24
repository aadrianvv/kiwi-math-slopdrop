import KiwiLean.P7a.Core
import KiwiLean.P7a.GrowingLower

/-! The asymptotic growing-deficit lower bound of §4. -/
namespace KiwiLean.P7a
open Filter Topology
noncomputable section

/- Normalize the useful rectangle inequalities by f n and n², respectively.
The arguments z, d, i stand for f/n, f √(2f)/n and 1/√(2f). -/
private def funds (z : ℝ) : ℝ := 1 + 2500 * z
private def cost (ε z i : ℝ) : ℝ := 1/2 - (1-ε/2) * i - 100*z
private def area (ε z d : ℝ) : ℝ := 1/4 - 50*z - funds z * (z + 4*d/ε)
private def cap (ε : ℝ) : ℝ := (1-ε/2)^2 / 8

private lemma normalized {n f u r ε : ℝ} (hn : 0 < n) (hf : 0 < f)
    (hu : 0 < u) (hs : u^2 = 2*f) (he : 0 < ε)
    (hcost : 0 < cost ε (f/n) u⁻¹)
    (h₁ : r * (n/2 - 2 * ((1-ε)*n/(2*u) + ε*n/(4*u)) - 100*f) ≤
      f*n + (100*f)^2/4)
    (h₂ : n^2/4 - (100*f)*n/2 - (f*n + (100*f)^2/4) * (1 + n/(ε*n/(4*u))) ≤
      r * ((1-ε)*n/(2*u) + ε*n/(4*u))^2) :
    area ε (f/n) (f*u/n) * cost ε (f/n) u⁻¹ ≤ funds (f/n) * cap ε := by
  have hb : (1-ε)*n/(2*u) + ε*n/(4*u) = (1-ε/2)*n/(2*u) := by ring
  rw [hb] at h₁ h₂
  have h₃ : r/f * cost ε (f/n) u⁻¹ ≤ funds (f/n) := by
    apply (mul_le_mul_iff_left₀ (mul_pos hf hn)).mp
    convert h₁ using 1
    · unfold cost
      field_simp
    · unfold funds
      field_simp
      ring
  have h₄ : area ε (f/n) (f*u/n) ≤ r/f * cap ε := by
    apply (mul_le_mul_iff_left₀ (pow_pos hn 2)).mp
    convert h₂ using 1
    · unfold area funds
      field_simp
      ring
    · unfold cap
      rw [div_pow, mul_pow 2 u, hs]
      field_simp
      ring
  exact (mul_le_mul_of_nonneg_right h₄ hcost.le).trans (by
    rw [mul_right_comm]
    exact mul_le_mul_of_nonneg_right h₃ (by unfold cap; positivity))

private lemma small_terms {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hs : Tendsto (fun n ↦ f n ^ 3 / (n:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n ↦ (Real.sqrt (2*f n))⁻¹) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ f n * Real.sqrt (2*f n) / (n:ℝ)) atTop (𝓝 0) ∧
    Tendsto (fun n ↦ f n / (n:ℝ)) atTop (𝓝 0) := by
  have hi : Tendsto (fun n ↦ (Real.sqrt (2*f n))⁻¹) atTop (𝓝 0) :=
    (Real.tendsto_sqrt_atTop.comp (hf.const_mul_atTop (by norm_num : (0:ℝ) < 2))).inv_tendsto_atTop
  have hd : Tendsto (fun n ↦ f n * Real.sqrt (2*f n) / (n:ℝ)) atTop (𝓝 0) := by
    have h := (hs.const_mul 2).sqrt
    rw [mul_zero, Real.sqrt_zero] at h
    refine h.congr' ?_
    filter_upwards [hf.eventually_gt_atTop 0] with n hn
    rw [← Real.sqrt_sq (show 0 ≤ f n * Real.sqrt (2*f n) / (n:ℝ) by positivity),
      div_pow, mul_pow, Real.sq_sqrt (by positivity)]
    congr 1
    ring
  refine ⟨hi, hd, ?_⟩
  have h := hd.mul hi
  rw [zero_mul] at h
  refine h.congr' ?_
  filter_upwards [hf.eventually_gt_atTop 0] with n hn
  have hp : 0 < Real.sqrt (2*f n) := by positivity
  field_simp

private lemma bound_at {n : ℕ} {f ε b : ℝ} (hn : 0 < (n : ℝ)) (hf : 0 < f)
    (he : 0 < ε) (he₁ : ε ≤ 1)
    (hgap : 3 * (1-ε) * (Real.sqrt (2*f))⁻¹ + 10^12 * (f/n) < 1)
    (hcost : 0 < cost ε (f/n) (Real.sqrt (2*f))⁻¹)
    (harea : funds (f/n) * cap ε <
      area ε (f/n) (f*Real.sqrt (2*f)/n) * cost ε (f/n) (Real.sqrt (2*f))⁻¹)
    (ha : Attains n ((n:ℝ)^2/4-f*n) b) : (1-ε)*n/(2*Real.sqrt (2*f)) ≤ b := by
  let u := Real.sqrt (2*f)
  have hu : 0 < u := by unfold u; positivity
  let B := (1-ε)*n/(2*u)
  have hB : 0 ≤ B := by unfold B; have := sub_nonneg.mpr he₁; positivity
  have hg : 10^12 * f < n - 6*B := by
    have hh := mul_lt_mul_of_pos_right hgap hn
    rw [add_mul, mul_assoc (10^12 : ℝ), div_mul_cancel₀ _ hn.ne'] at hh
    change 3 * (1-ε) * u⁻¹ * n + 10^12*f < (1:ℝ) * n at hh
    unfold B
    rw [div_eq_mul_inv, mul_inv]
    linarith only [hh]
  by_contra! hlt
  obtain ⟨V, _, _, G, _, hV, hc, hm, hb⟩ := ha
  have hv : size V = n := by unfold size; rw [hV]
  have hb' : BookBound G B := fun x y hxy ↦ (hb x y hxy).trans hlt.le
  have hm' : size V ^ 2 / 4 - f * size V ≤ edges G := by rw [hv]; exact hm.le
  obtain ⟨A, D, S, H⟩ := exists_core G (by rwa [hv]) hf.le
    (by rw [hv]; linarith only [hg, hB]) (by rwa [hv]) hb' hc hm'
  obtain ⟨r, _, h₁, h₂⟩ := H.growing_bound hc hb' hm'
    (show 0 < ε*n/(4*u) by positivity)
  rw [hv] at h₁ h₂
  exact harea.not_ge (normalized hn hf hu (Real.sq_sqrt (by positivity)) he hcost h₁ h₂)

/-- As soon as f tends to infinity and f³/n² tends to zero, every eligible
graph eventually has booksize at least (1-ε)n/(2√(2f)). -/
theorem growing_lower {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hs : Tendsto (fun n ↦ f n ^ 3 / (n:ℝ)^2) atTop (𝓝 0)) {ε : ℝ} (he : 0 < ε) :
    ∀ᶠ n : ℕ in atTop, ∀ b : ℝ, Attains n ((n:ℝ)^2/4-f n*n) b →
      (1-ε)*n/(2*Real.sqrt (2*f n)) ≤ b := by
  obtain ⟨hi, hd, hz⟩ := small_terms hf hs
  let δ := min ε 1
  have he' : 0 < δ := lt_min he zero_lt_one
  have hδ : δ ≤ 1 := min_le_right _ _
  have hgap := (hi.const_mul (3 * (1-δ))).add (hz.const_mul (10^12))
  have hfund : Tendsto (fun n ↦ funds (f n / n)) atTop (𝓝 1) := by
    simpa [funds] using (tendsto_const_nhds (x := (1:ℝ))).add (hz.const_mul 2500)
  have hcost : Tendsto (fun n ↦ cost δ (f n / n) (Real.sqrt (2*f n))⁻¹) atTop (𝓝 (1/2)) := by
    simpa [cost] using ((tendsto_const_nhds (x := (1/2:ℝ))).sub
      (hi.const_mul (1-δ/2))).sub (hz.const_mul 100)
  have harea : Tendsto (fun n ↦ area δ (f n / n) (f n * Real.sqrt (2*f n)/n)) atTop
      (𝓝 (1/4)) := by
    simpa [area, funds] using ((tendsto_const_nhds (x := (1/4:ℝ))).sub
      (hz.const_mul 50)).sub (hfund.mul (hz.add ((hd.const_mul 4).div_const δ)))
  have hlim : 1 * cap δ < 1/4 * (1/2) := by
    unfold cap
    nlinarith
  filter_upwards [eventually_gt_atTop 0, hf.eventually_gt_atTop 0,
    hgap.eventually_lt_const (by norm_num : 3 * (1-δ) * 0 + 10^12 * 0 < 1),
    hcost.eventually_const_lt (by norm_num : (0:ℝ) < 1/2),
    (hfund.mul_const (cap δ)).eventually_lt (harea.mul hcost) hlim]
    with n hn hf' hg hc ha b hb
  refine le_trans ?_ (bound_at (Nat.cast_pos.mpr hn) hf' he' hδ hg hc ha hb)
  exact div_le_div_of_nonneg_right
    (mul_le_mul_of_nonneg_right (sub_le_sub_left (min_le_left _ _) _) (by positivity))
    (by positivity)

end
end KiwiLean.P7a
