import RadialPolynomialSlope
namespace KiwiLean.P3a
open Filter
open scoped Topology BigOperators

/-- At the positive point of the circle the logarithmic radial slope is
exactly one over the number of ordered slots. -/
theorem positive_radial_log_slope {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N C : ℕ) (hc : 0<C) (hcount : ∀ n ≥ N, repCount w A n = C) :
    Tendsto (fun x : ℝ => Real.log (radialIndicator A (radialParameter x))/x)
      atTop (𝓝 ((Fintype.card ι : ℝ)⁻¹)) := by
  obtain ⟨r₀,hr₀0,hr₀1,hb⟩ := positive_radial_power_bounds w hw A hA N C hc hcount
  let d : ℝ := Fintype.card ι
  have hd : 0 < d := by change (0:ℝ) < (Fintype.card ι : ℕ); exact_mod_cast (Fintype.card_pos (α:=ι))
  let U : ℝ := 2*(C:ℝ)*(∑ i,w i : ℕ)
  let L : ℝ := (C:ℝ)/2
  have hL : 0<L := by
    have hcR : (0:ℝ)<C := by exact_mod_cast hc
    exact div_pos hcR (by norm_num)
  have hlarge := (tendsto_order.1 radialParameter_tendsto_one).1 r₀ hr₀1
  let g (x : ℝ) := 1-radialParameter x
  let F (x : ℝ) := radialIndicator A (radialParameter x)
  have hg (x : ℝ) : 0<g x := sub_pos.mpr (radialParameter_lt_one x)
  have hF (x : ℝ) : 0<F x := zero_lt_one.trans_le
    (radialIndicator_one_le A hA (radialParameter_pos x).le (radialParameter_lt_one x))
  have hLog : ∀ᶠ x in atTop, Real.log L ≤ Real.log (g x)+d*Real.log (F x) ∧
      Real.log (g x)+d*Real.log (F x) ≤ Real.log U := by
    filter_upwards [hlarge] with x hx
    obtain ⟨HL,HU⟩ := hb _ hx.le (radialParameter_lt_one x)
    change L ≤ g x*(F x)^Fintype.card ι at HL
    change g x*(F x)^Fintype.card ι ≤ U at HU
    have H := Real.log_le_log hL HL
    have HH := Real.log_le_log (mul_pos (hg x) (pow_pos (hF x) _)) HU
    rw [Real.log_mul (hg x).ne' (pow_ne_zero _ (hF x).ne'),Real.log_pow] at H HH
    exact ⟨H,HH⟩
  let P (x : ℝ) := (Real.log (g x)+d*Real.log (F x))/x
  have ht (a : ℝ) : Tendsto (fun x : ℝ => a/x) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  have hP : Tendsto P atTop (𝓝 0) := by
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' (ht (Real.log L)) (ht (Real.log U))
    · filter_upwards [hLog,eventually_ge_atTop (1:ℝ)] with x hx h1
      exact div_le_div_of_nonneg_right hx.1 (by linarith)
    · filter_upwards [hLog,eventually_ge_atTop (1:ℝ)] with x hx h1
      exact div_le_div_of_nonneg_right hx.2 (by linarith)
  have H := hP.sub radial_log_gap_slope
  have he (x : ℝ) : P x - Real.log (1-radialParameter x)/x =
      d*(Real.log (F x)/x) := by
    change (Real.log (g x)+d*Real.log (F x))/x - Real.log (g x)/x = _
    rw [add_div,mul_div_assoc]
    ring
  simp only [he, zero_sub, neg_neg] at H
  have HH := H.const_mul d⁻¹
  simpa only [← mul_assoc,inv_mul_cancel₀ hd.ne',one_mul,mul_one] using HH

#print axioms positive_radial_log_slope
end KiwiLean.P3a
