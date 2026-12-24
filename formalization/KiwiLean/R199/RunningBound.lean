import KiwiLean.R199.LogRecurrence

/-!
# R199: propagation from any earlier average

A running integral inequality propagates an earlier averaged bound
to every later point. A maximum of the error-corrected running
average on the intervening compact interval suffices; no derivative
or continuity of the sign mean itself is required.
-/

namespace KiwiLean.R199

open Finset MeasureTheory Real
noncomputable section

theorem running_maximum {f : ℝ → ℝ} {e u v : ℝ} (hu : 0 < u) (hv : u ≤ v)
    (hi : IntervalIntegrable f volume 0 v)
    (h : ∀ t ∈ Set.Icc u v, f t * t ≤ (∫ x in 0..t, f x) + e) :
    f v * u ≤ (∫ x in 0..u, f x) + e := by
  let G := fun t => ((∫ x in 0..t, f x) + e) / t
  have vp := hu.trans_le hv
  have h₀ : IntegrableOn f (Set.uIcc 0 v) := by
    rw [Set.uIcc_of_le vp.le]
    exact (intervalIntegrable_iff_integrableOn_Icc_of_le vp.le).mp hi
  have hc := intervalIntegral.continuousOn_primitive_interval h₀
  rw [Set.uIcc_of_le vp.le] at hc
  have continuous : ContinuousOn G (Set.Icc u v) :=
    ((hc.mono (Set.Icc_subset_Icc_left hu.le)).add continuousOn_const).div continuousOn_id
      (fun t ht => (hu.trans_le ht.1).ne')
  obtain ⟨s,hs,maxi⟩ := isCompact_Icc.exists_isMaxOn (Set.nonempty_Icc.mpr hv) continuous
  have est (t : ℝ) (ht : t ∈ Set.Icc u v) : f t ≤ G s :=
    ((le_div_iff₀ (hu.trans_le ht.1)).mpr (h t ht)).trans (maxi ht)
  have bu : IntervalIntegrable f volume 0 u := hi.mono_set (by
    rw [Set.uIcc_of_le hu.le,Set.uIcc_of_le vp.le]
    exact Set.Icc_subset_Icc_right hv)
  have bs : IntervalIntegrable f volume u s := hi.mono_set (by
    rw [Set.uIcc_of_le hs.1,Set.uIcc_of_le vp.le]
    exact Set.Icc_subset_Icc hu.le hs.2)
  have up : (∫ x in u..s, f x) ≤ (s-u)*G s := by
    apply (intervalIntegral.integral_mono_on hs.1 bs
      (g := fun _ => G s) intervalIntegrable_const
      (fun x hx => est x ⟨hx.1,hx.2.trans hs.2⟩)).trans_eq
    rw [intervalIntegral.integral_const,smul_eq_mul]
  have eq : G s * s = (∫ x in 0..s, f x) + e := div_mul_cancel₀ _ (hu.trans_le hs.1).ne'
  apply le_trans (mul_le_mul_of_nonneg_right (est v ⟨hv,le_rfl⟩) hu.le)
  linarith [intervalIntegral.integral_add_adjacent_intervals bu bs]

namespace Sign

variable (h : Sign)

theorem negPrimes_mono {M N : ℕ} (hm : M ≤ N) : h.negPrimes M ⊆ h.negPrimes N :=
  filter_subset_filter _ (Nat.primesLE_mono hm)

theorem running_log {u v C : ℝ} (hu : 0 < u) (hv : u ≤ v)
    (hc : mass (h.negPrimes ⌊exp v⌋₊) ≤ C) :
    |h.avg (exp v)| * u ≤ (∫ t in 0..u, |h.avg (exp t)|) + 32*exp (4*C) := by
  have hi := (h.avg_exp_integrable (Real.one_le_exp (hu.trans_le hv).le)).abs
  rw [log_exp] at hi
  refine running_maximum hu hv hi ?_
  intro t ht
  have hsub := h.negPrimes_mono (Nat.floor_mono (exp_le_exp.mpr ht.2))
  have hl := h.log_bound (Real.one_le_exp (hu.trans_le ht.1).le)
    ((mass_mono hsub).trans hc)
  rwa [log_exp] at hl

theorem running_bound {u v y C : ℝ} (hy : 1 < y) (hu : 0 < u) (hv : u ≤ v)
    (hc : mass (h.negPrimes ⌊exp (log y * v)⌋₊) ≤ C) :
    |h.avg (exp (log y * v))| * u ≤
      (∫ t in 0..u, |h.avg (exp (log y * t))|) + 32*exp (4*C)/log y := by
  have ly := log_pos hy
  have h₀ := h.running_log (mul_pos ly hu) (mul_le_mul_of_nonneg_left hv ly.le) hc
  rw [intervalIntegral.integral_comp_mul_left (fun t => |h.avg (exp t)|) ly.ne',
    mul_zero,smul_eq_mul,← div_eq_inv_mul,← add_div,le_div_iff₀ ly]
  linarith

theorem scaled_integrable {u y : ℝ} (hy : 1 < y) (hu : 0 ≤ u) :
    IntervalIntegrable (fun t => h.avg (exp (log y*t))) volume 0 u := by
  have ly := log_pos hy
  have hi := (h.avg_exp_integrable (Real.one_le_exp (mul_nonneg ly.le hu))).comp_mul_left
    (c := log y)
  rwa [log_exp,zero_div,mul_div_cancel_left₀ _ ly.ne'] at hi

end Sign
end
end KiwiLean.R199
