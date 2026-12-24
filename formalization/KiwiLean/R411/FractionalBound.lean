import KiwiLean.R411.FractionalMonotone
import KiwiLean.R411.HalfLineEstimate

/-! # The fractional-test lower estimate

After writing the draft's integration variable as `x = t²`, compare the
normalized jet difference to the Cauchy kernel. On the tail starting at
`t = √Δ / q`, the total loss compared to the full kernel is bounded by the
sum of its missing initial integral and the integral of the error `Δ/t²`.
-/

namespace KiwiLean.R411

open MeasureTheory Set Real Filter
open scoped Topology

private theorem tail_error {d q : ℝ} (hd : 0 ≤ d) (hq : 0 < q) :
    IntegrableOn (fun t => d^2 / t^2) (Ioi (d/q)) ∧
    (∫ t in Ioi (d/q), d^2 / t^2) = d*q := by
  rcases hd.eq_or_lt with he | hd
  · subst d
    simp
  have h0 : 0 < d/q := by positivity
  have hc : ContinuousWithinAt (fun t => -d^2 / t) (Ici (d/q)) (d/q) :=
    (continuousAt_const.div continuousAt_id h0.ne').continuousWithinAt
  have hder (t : ℝ) (ht : t ∈ Ioi (d/q)) :
      HasDerivAt (fun t => -d^2 / t) (d^2/t^2) t := by
    simpa using! (hasDerivAt_const t (-(d^2))).div (hasDerivAt_id' t)
      (show t ≠ 0 from (h0.trans ht).ne')
  have hp (t : ℝ) (_ : t ∈ Ioi (d/q)) : 0 ≤ d^2 / t^2 := by positivity
  have ht : Tendsto (fun t : ℝ => -d^2/t) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_id
  refine ⟨integrableOn_Ioi_deriv_of_nonneg hc hder hp ht, ?_⟩
  rw [integral_Ioi_of_hasDerivAt_of_nonneg hc hder hp ht]
  field_simp
  ring

private theorem fractional_tail {d q a : ℝ} (hd : 0 ≤ d) (hq : 0 < q) (ha : 0 < a)
    {V : ℝ → ℝ} (hi : IntegrableOn V (Ioi 0)) (hp : ∀ t, 0 < t → 0 ≤ V t)
    (hb : ∀ t, 0 < t → a * (q^2 / (1+(q*t)^2) - d^2/t^2) ≤ V t) :
    a*q * (1 - 4*d/π) ≤ (2/π) * ∫ t in Ioi (0 : ℝ), V t := by
  let c := d/q
  have hc : 0 ≤ c := by unfold c; positivity
  have hs : Ioi c ⊆ Ioi (0 : ℝ) := Ioi_subset_Ioi hc
  let L := fun t => q^2 / (1+(q*t)^2)
  have hder (t : ℝ) (_ : t ∈ Ioi c) :
      HasDerivAt (fun t => q * arctan (q*t)) (L t) t := by
    convert ((hasDerivAt_arctan (q*t)).comp t ((hasDerivAt_id' t).const_mul q)).const_mul q using 1
    · rfl
    unfold L
    ring
  have hpos (t : ℝ) (_ : t ∈ Ioi c) : 0 ≤ L t := by unfold L; positivity
  have ht : Tendsto (fun t => q * arctan (q*t)) atTop (𝓝 (q * (π/2))) :=
    (tendsto_arctan_atTop.mono_right nhdsWithin_le_nhds |>.comp
      (tendsto_id.const_mul_atTop hq)).const_mul q
  have hcon : ContinuousWithinAt (fun t => q * arctan (q*t)) (Ici c) c :=
    (show Continuous (fun t => q * arctan (q*t)) by fun_prop).continuousWithinAt
  have hL := integrableOn_Ioi_deriv_of_nonneg hcon hder hpos ht
  have he := integral_Ioi_of_hasDerivAt_of_nonneg hcon hder hpos ht
  rw [show q*c = d by unfold c; field_simp] at he
  obtain ⟨hB, heB⟩ := tail_error hd hq
  have hmono := setIntegral_mono_on ((hL.sub hB).const_mul a) (hi.mono_set hs)
    measurableSet_Ioi (fun t ht => hb t (hs ht))
  have hfull : (∫ t in Ioi c, V t) ≤ ∫ t in Ioi (0 : ℝ), V t := by
    apply setIntegral_mono_set hi _ (Eventually.of_forall hs)
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact hp t ht
  change (∫ t in Ioi c, d^2 / t^2) = d*q at heB
  simp only [Pi.sub_def, integral_const_mul, integral_sub hL hB, he, heB] at hmono
  have hlow : a*q*(π/2 - 2*d) ≤ ∫ t in Ioi (0 : ℝ), V t := by
    refine le_trans ?_ (hmono.trans hfull)
    linarith only [mul_le_mul_of_nonneg_left (arctan_le_self hd) (mul_pos ha hq).le]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left hlow (by positivity : 0 ≤ 2/π))
  apply le_of_eq
  field_simp
  ring

/-- The integrand in the fractional test in the square-root variable. -/
noncomputable def fractionalDifference (n k : ℕ) (z t : ℝ) :=
  (laplaceJet n z k / coeff n k - laplaceJet n (z+t^2) k / coeff n k) / t^2

theorem fractional_lower {n i : ℕ} (hi : i+2 < n) {z : ℝ} (hz : 0 < z)
    (hint : IntegrableOn (fractionalDifference n (i+1) z) (Ioi 0)) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    let Δ := z*(S-R)/(1+z*S)
    √R * (1-4*√Δ/π) / (1+z*R)^(3/2 : ℝ) ≤
      (2/π) * ∫ t in Ioi (0 : ℝ), fractionalDifference n (i+1) z t := by
  let R := coeff n i / coeff n (i+1)
  let S := coeff n (i+1) / coeff n (i+2)
  let Δ := z*(S-R)/(1+z*S)
  let q := √(R/(1+z*R))
  have hr : 0 < R := div_pos (coeff_pos (by omega)) (coeff_pos (by omega))
  have hs : 0 < S := div_pos (coeff_pos (by omega)) (coeff_pos (by omega))
  have hq : 0 < q := by unfold q; positivity
  have hD : Δ ≤ (√Δ)^2 := by
    rcases le_total 0 Δ with h | h
    · exact (Real.sq_sqrt h).symm.le
    · exact h.trans (sq_nonneg _)
  have ha : 0 < 1 / (1+z*R) := by positivity
  have he : √R * (1-4*√Δ/π) / (1+z*R)^(3/2 : ℝ) =
      1 / (1+z*R) * q * (1-4*√Δ/π) := by
    rw [show (3/2 : ℝ) = 1+1/2 by norm_num, Real.rpow_add (by positivity),
      Real.rpow_one, ← Real.sqrt_eq_rpow]
    unfold q
    rw [Real.sqrt_div hr.le]
    field_simp
  refine he.le.trans (fractional_tail (Real.sqrt_nonneg Δ) hq ha hint ?_ ?_)
  · intro t _
    exact div_nonneg (sub_nonneg.mpr (laplaceJet_antitone_scale (by omega) hz.le
      (le_add_of_nonneg_right (sq_nonneg t)))) (sq_nonneg t)
  intro t ht
  have hl := (laplaceJet_squeeze hi hz.le).1
  have hu := (laplaceJet_squeeze hi (show 0 ≤ z+t^2 by positivity)).2
  unfold fractionalDifference
  refine le_trans ?_ (div_le_div_of_nonneg_right (sub_le_sub hl hu) (sq_nonneg t))
  refine le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right hD (sq_nonneg t)) _) ha.le) ?_
  apply le_of_eq
  rw [mul_pow, show q^2 = R/(1+z*R) from Real.sq_sqrt (by positivity)]
  change _ = (1/(1+z*S) - 1/(1+(z+t^2)*R))/t^2
  unfold Δ
  field_simp
  ring

#print axioms fractional_lower

end KiwiLean.R411
