import KiwiLean.R411.ReciprocalTail

/-! # Reduction of the fractional norm estimate to (19)

A real linear functional attaining the norm allows the second mean value
theorem to remove the monotone attenuation from the oscillatory integral.
Together with the tail estimate this gives the constant `F` of §5.
-/

namespace KiwiLean.R411

open Complex MeasureTheory Set Real Filter KiwiLean.R411.Oscillation intervalIntegral

variable {n : ℕ} {φ : ℝ → ℝ} {z t : ℝ}

private theorem remove_attenuation {a : ℝ} (ha : 0 ≤ a) (hn : 0 < n)
    (hi : IntegrableOn (reciprocalIntegrand n φ z t) (Ioc 0 a)) :
    ∃ b ∈ Icc 0 a, ‖∫ y in Ioc (0 : ℝ) a, reciprocalIntegrand n φ z t y‖ ≤
      ‖∫ y in Ioc (0 : ℝ) b, (√y)⁻¹ • wave (φ y - 1.5 * Real.arctan (z*y) + t/y)‖ := by
  let f := fun y => (√y)⁻¹ • wave (φ y - 1.5 * Real.arctan (z*y) + t/y)
  let d := attenuation n z
  have hd : AntitoneOn d (Icc 0 a) :=
    (attenuation_antitone n z).mono Icc_subset_Ici_self
  have hdi : MonotoneOn (fun x => (d x)⁻¹) (Icc 0 a) := by
    intro x hx y hy hxy
    exact (inv_le_inv₀ (attenuation_pos n z hx.1) (attenuation_pos n z hy.1)).mpr (hd hx hy hxy)
  have hfi : IntegrableOn f (Ioc 0 a) := by
    apply (hi.smul_of_top_right ((hdi.memLp_isCompact isCompact_Icc).mono_measure
      (Measure.restrict_mono_set volume Ioc_subset_Icc_self))).congr
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with y hy
    change (d y)⁻¹ • d y • f y = f y
    rw [inv_smul_smul₀ (attenuation_pos n z hy.1.le).ne']
  have hi' : IntervalIntegrable (fun y => d y • f y) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr hi
  obtain ⟨L, hL, hv⟩ := exists_dual_vector'' ℝ (∫ y in (0 : ℝ)..a, d y • f y)
  have hli : IntervalIntegrable (fun y => L (f y)) volume 0 a :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le ha).mpr (L.integrable_comp hfi)
  obtain ⟨b, hb, he⟩ := exists_eq_const_mul_intervalIntegral_of_nonneg_of_antitoneOn ha
    (attenuation_pos n z ha).le hd hli
  refine ⟨b, hb, ?_⟩
  have hfb : IntervalIntegrable f volume 0 b :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hb.1).mpr
      (hfi.mono_set (Ioc_subset_Ioc le_rfl hb.2))
  rw [attenuation_zero n hn z, one_mul, L.intervalIntegral_comp_comm hfb] at he
  rw [← intervalIntegral.integral_of_le ha, ← intervalIntegral.integral_of_le hb.1]
  change ‖∫ y in (0 : ℝ)..a, d y • f y‖ ≤ ‖∫ y in (0 : ℝ)..b, f y‖
  change L _ = ‖∫ y in (0 : ℝ)..a, d y • f y‖ at hv
  rw [← hv, ← L.intervalIntegral_comp_comm hi']
  simp only [d, map_smul, smul_eq_mul, he]
  exact (le_abs_self _).trans (by simpa using L.le_of_opNorm_le hL (∫ y in (0 : ℝ)..b, f y))

noncomputable def fractionalF (n : ℕ) (z : ℝ) :=
  (1/π) * (2.78 / √(2*n/π - 1.5*z) + 2.3/n)

/-- The oscillatory estimate required of the unwrapped argument of the denominator. -/
def FractionalOscillation (n : ℕ) (z : ℝ) (φ : ℝ → ℝ) : Prop :=
  ∀ t : ℝ, 0 ≤ t → ∀ b : ℝ, 0 < b → b ≤ frequencyCut n →
    ‖∫ y in Ioc (0 : ℝ) b, (√y)⁻¹ • wave (φ y - 1.5 * Real.arctan (z*y) + t/y)‖ ≤
      2.78 / √(2*n/π - 1.5*z)

theorem FundamentalSolution.fractional_uniform {g : ℕ → ℝ → ℝ} (hg : FundamentalSolution n g)
    (hn : 11 ≤ n) (hz : 0 < z)
    (hφ : ∀ y : ℝ, 0 < y → complexDenom n (I*y) =
      (‖complexDenom n (I*y)‖ : ℂ) * wave (φ y))
    (hosc : FractionalOscillation n z φ) (ht : 0 ≤ t) :
    |fractionalTest g n z t| ≤ fractionalF n z := by
  let a := frequencyCut n
  let f := reciprocalIntegrand n φ z t
  have ha : 0 ≤ a := (by norm_num : (0 : ℝ) ≤ 0.9).trans (frequencyCut_bounds hn).1
  have hi := (reciprocal_integral hg.pos hz hφ t).1
  have hl : IntegrableOn f (Ioc 0 a) := hi.mono_set Ioc_subset_Ioi_self
  have hr : IntegrableOn f (Ioi a) := hi.mono_set (Ioi_subset_Ioi ha)
  obtain ⟨b, hb, he⟩ := remove_attenuation ha hg.pos hl
  have hlow : ‖∫ y in Ioc (0 : ℝ) a, f y‖ ≤ 2.78 / √(2*n/π - 1.5*z) := by
    apply he.trans
    rcases hb.1.eq_or_lt with h | h
    · subst b
      rw [Ioc_self, setIntegral_empty, norm_zero]
      positivity
    · exact hosc t ht b h hb.2
  have hhigh := reciprocal_tail hn hi
  refine (hg.fractional_reciprocal hz ht hφ).trans ?_
  unfold fractionalF
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [← Ioc_union_Ioi_eq_Ioi ha, setIntegral_union (Ioc_disjoint_Ioi le_rfl)
    measurableSet_Ioi hl hr]
  exact (norm_add_le _ _).trans (add_le_add hlow hhigh)

/-- The smooth test and both norm bounds, assuming the phase estimate (19). -/
theorem exists_fractional_test_of_oscillation {i : ℕ} (hn : 11 ≤ n) (hi : i+2 < n) (hz : 0 < z)
    (hφ : ∀ y : ℝ, 0 < y → complexDenom n (I*y) =
      (‖complexDenom n (I*y)‖ : ℂ) * wave (φ y))
    (hosc : FractionalOscillation n z φ) :
    let R := coeff n i / coeff n (i+1)
    let S := coeff n (i+1) / coeff n (i+2)
    let Δ := z*(S-R)/(1+z*S)
    ∃ f : ℝ → ℝ, ContDiff ℝ n f ∧ (∀ t : ℝ, 0 ≤ t → |f t| ≤ fractionalF n z) ∧
      (∀ t : ℝ, 0 ≤ t → |iteratedDeriv n f t| ≤ fractionalG n z) ∧
      √R * (1-4*√Δ/π) / (1+z*R)^(3/2 : ℝ) ≤
        |iteratedDeriv (i+1) f 0| / coeff n (i+1) := by
  obtain ⟨c, hg⟩ := exists_expFamily (n := n) (by omega)
  have hr (j : Fin n) : (stableRoot n j.val).re < 0 := stableRoot_re_neg j.isLt
  exact ⟨_, fractionalTest_smooth hr hz, fun _ ht => hg.fractional_uniform hn hz hφ hosc ht,
    fun _ ht => fractionalTest_highest (by omega) hg hz ht, fractionalTest_lower hr hg hi hz⟩

#print axioms exists_fractional_test_of_oscillation

end KiwiLean.R411
