import KiwiLean.R191.KernelRadial
import KiwiLean.R191.PolarProduct
import Mathlib.Analysis.Convex.Measure

/-! # R191 §2, equation (5) and the common-cap domination

This file uses no analytic operator estimate. Its input is just a compact
convex set in Euclidean space, with ordinary Lebesgue volume. The lower
bound uses the actual polar and Macbeath sets, and the final statements
are for the two-point cap relation, not an arbitrary abstract kernel.
-/
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal InnerProductSpace

noncomputable section
namespace KiwiLean.R191

variable {d : ℕ} {K : Set (Ambient d)} {x y : Ambient d}

/-- Multiplicative form of the second assertion of (5). -/
theorem one_le_capKernel_mul_macbeath (hK : IsCompact K) (hc : Convex ℝ K)
    (hz : midpoint ℝ x y ∈ interior K) :
    1 ≤ capKernel K x y * ((d.factorial : ℝ≥0∞) * volume (macbeath K (midpoint ℝ x y))) := by
  let z := midpoint ℝ x y
  let D := centered K z
  let f : ℝ≥0∞ := d.factorial
  let a : ℝ≥0∞ := 2 ^ d
  have hf0 : f ≠ 0 := Nat.cast_ne_zero.mpr d.factorial_pos.ne'
  have hf : f ≠ ⊤ := ENNReal.natCast_ne_top _
  have ha0 : a ≠ 0 := pow_ne_zero _ (by norm_num)
  have ha : a ≠ ⊤ := ENNReal.pow_ne_top (by norm_num)
  have h := polar_macbeath_product (isCompact_centered hK z) (convex_centered hc z)
    (zero_mem_interior_centered hz)
  rw [capKernel_eq_polar hK (interior_subset hz), volume_macbeath_centered K z]
  calc
    (1 : ℝ≥0∞) = (f * f⁻¹) * (a⁻¹ * a) * (f * f⁻¹) := by
      rw [ENNReal.mul_inv_cancel hf0 hf, ENNReal.inv_mul_cancel ha0 ha, mul_one, mul_one]
    _ = (f / a * f) * (f⁻¹ * (a * f⁻¹)) := by rw [div_eq_mul_inv]; ac_rfl
    _ ≤ (f / a * f) * (volume (polar D) * volume (macbeath D 0)) := mul_le_mul_right h _
    _ = (f / a * volume (polar D)) * (f * volume (macbeath D 0)) := mul_mul_mul_comm _ _ _ _

/-- Both assertions in equation (5), with the exact constants. -/
theorem capKernel_eq_and_lower (hK : IsCompact K) (hc : Convex ℝ K)
    (hz : midpoint ℝ x y ∈ interior K) :
    capKernel K x y = (d.factorial : ℝ≥0∞) / 2 ^ d *
        volume (polar (centered K (midpoint ℝ x y))) ∧
      1 / ((d.factorial : ℝ≥0∞) * volume (macbeath K (midpoint ℝ x y))) ≤ capKernel K x y := by
  refine ⟨capKernel_eq_polar hK (interior_subset hz), ?_⟩
  have hm := one_le_capKernel_mul_macbeath hK hc hz
  have hne : (d.factorial : ℝ≥0∞) * volume (macbeath K (midpoint ℝ x y)) ≠ 0 := by
    intro he
    rw [he, mul_zero] at hm
    exact zero_lt_one.not_ge hm
  exact (ENNReal.div_le_iff hne (ENNReal.mul_ne_top (ENNReal.natCast_ne_top _)
    (isCompact_macbeath hK _).measure_ne_top)).mpr hm

theorem capKernel_ne_top (hK : IsCompact K) (hz : midpoint ℝ x y ∈ interior K) :
    capKernel K x y ≠ ⊤ := by
  rw [capKernel_eq_polar hK (interior_subset hz)]
  refine ENNReal.mul_ne_top ?_ (isCompact_polar (isCompact_centered hK _)
    (zero_mem_interior_centered hz)).measure_ne_top
  exact ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)

/-- A genuine small common cap forces the kernel lower bound at an
interior midpoint. The volume threshold is in extended nonnegative reals. -/
theorem one_le_capKernel_of_smallCaps (hK : IsCompact K) (hc : Convex ℝ K)
    (hz : midpoint ℝ x y ∈ interior K) {t : ℝ≥0∞} {C : Set (Ambient d)}
    (hC : C ∈ smallCaps volume K t) (hx : x ∈ C) (hy : y ∈ C) :
    1 ≤ 2 * d.factorial * t * capKernel K x y := by
  have hm := measure_macbeath_le_of_smallCaps hC ((convex_smallCaps hc hC).midpoint_mem hx hy)
  refine (one_le_capKernel_mul_macbeath hK hc hz).trans ?_
  refine (mul_le_mul_right (mul_le_mul_right hm (d.factorial : ℝ≥0∞)) (capKernel K x y)).trans_eq ?_
  ac_rfl

/-- Pairwise interiority is automatic almost everywhere. -/
theorem ae_midpoint_interior (hc : Convex ℝ K) :
    ∀ᵐ p ∂(volume.restrict K).prod (volume.restrict K), midpoint ℝ p.1 p.2 ∈ interior K := by
  have hi : ∀ᵐ x ∂volume.restrict K, x ∈ interior K := by
    apply (ae_restrict_iff'₀ (hc.nullMeasurableSet volume)).mpr
    have hfr : ∀ᵐ x ∂volume, x ∉ frontier K := by
      rw [ae_iff]
      simpa using hc.addHaar_frontier volume
    filter_upwards [hfr] with x hx hK
    by_contra hn
    exact hx ⟨subset_closure hK, hn⟩
  filter_upwards [Measure.quasiMeasurePreserving_fst.ae hi,
    Measure.quasiMeasurePreserving_snd.ae hi] with p hx hy
  exact hc.interior.midpoint_mem hx hy

/-- The domination following (5), in the natural extended-kernel form. -/
theorem ae_commonCap_le_capKernel (hK : IsCompact K) (hc : Convex ℝ K) (t : ℝ≥0∞) :
    ∀ᵐ p ∂(volume.restrict K).prod (volume.restrict K),
      {q : Ambient d × Ambient d | ∃ C ∈ smallCaps volume K t, q.1 ∈ C ∧ q.2 ∈ C}.indicator
        (fun _ => (1 : ℝ≥0∞)) p ≤ 2 * d.factorial * t * capKernel K p.1 p.2 := by
  filter_upwards [ae_midpoint_interior hc] with p hp
  by_cases h : p ∈ {q : Ambient d × Ambient d | ∃ C ∈ smallCaps volume K t, q.1 ∈ C ∧ q.2 ∈ C}
  · rw [indicator_of_mem h]
    obtain ⟨C, hC, hx, hy⟩ := h
    exact one_le_capKernel_of_smallCaps hK hc hp hC hx hy
  rw [indicator_of_notMem h]
  exact zero_le

/-- Real-valued version used when testing the incident-pair operator.
The exceptional infinite values are removed *before* taking real parts. -/
theorem ae_commonCap_le_capKernel_real (hK : IsCompact K) (hc : Convex ℝ K)
    {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ p ∂(volume.restrict K).prod (volume.restrict K),
      {q : Ambient d × Ambient d | ∃ C ∈ smallCaps volume K (ENNReal.ofReal t),
        q.1 ∈ C ∧ q.2 ∈ C}.indicator (fun _ => (1 : ℝ)) p ≤
          2 * d.factorial * t * (capKernel K p.1 p.2).toReal := by
  filter_upwards [ae_midpoint_interior hc, ae_commonCap_le_capKernel hK hc (ENNReal.ofReal t)]
    with p hp h
  have hu := ENNReal.toReal_mono (ENNReal.mul_ne_top (by finiteness)
    (capKernel_ne_top hK hp)) h
  rw [ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal ht,
    ENNReal.toReal_natCast, ENNReal.toReal_ofNat] at hu
  by_cases hi : p ∈ {q : Ambient d × Ambient d | ∃ C ∈ smallCaps volume K (ENNReal.ofReal t),
      q.1 ∈ C ∧ q.2 ∈ C}
  · rw [indicator_of_mem hi, ENNReal.toReal_one] at hu
    rwa [indicator_of_mem hi]
  rw [indicator_of_notMem hi, ENNReal.toReal_zero] at hu
  rwa [indicator_of_notMem hi]

/-- The exact comparison for the Gram/Tonelli operator: take the
extended nonnegative embedding of the real-valued incident indicator. -/
theorem ae_commonCap_ofReal_le (hK : IsCompact K) (hc : Convex ℝ K) {t : ℝ} (ht : 0 ≤ t) :
    ∀ᵐ p ∂(volume.restrict K).prod (volume.restrict K),
      ENNReal.ofReal ({q : Ambient d × Ambient d | ∃ C ∈ smallCaps volume K (ENNReal.ofReal t),
        q.1 ∈ C ∧ q.2 ∈ C}.indicator (fun _ => (1 : ℝ)) p) ≤
          ENNReal.ofReal (2 * d.factorial * t) * capKernel K p.1 p.2 := by
  filter_upwards [ae_midpoint_interior hc, ae_commonCap_le_capKernel_real hK hc ht] with p hp h
  have he := ENNReal.ofReal_le_ofReal h
  rwa [ENNReal.ofReal_mul (by positivity : 0 ≤ 2 * (d.factorial : ℝ) * t),
    ENNReal.ofReal_toReal (capKernel_ne_top hK hp)] at he

end KiwiLean.R191
end
