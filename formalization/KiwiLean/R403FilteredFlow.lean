import KiwiLean.R403FilterBand

/-!
# R403 Part II §3: one-parameter filters and scalar spectral measures

A positive filter changes the diagonal law by multiplication by its
symbol. Polarizing the resulting identity gives all mixed scalar bands.
No vector-valued distributional Fourier transform is needed.
-/

open Filter MeasureTheory ProbabilityTheory Set TopologicalSpace Topology
open scoped ENNReal ComplexInnerProductSpace ComplexConjugate
noncomputable section
namespace KiwiLean.R403.Cotlar

structure Window (k : ℝ → ℂ) (w : ℝ → ℝ) : Prop where
  kernel : Integrable k
  meas : Measurable w
  nonneg : ∀ x, 0 ≤ w x
  le_one : ∀ x, w x ≤ 1
  value : ∀ x, symbol k x = w x

def weight (μ : Measure ℝ) (w : ℝ → ℝ) : Measure ℝ := μ.withDensity fun x ↦ ENNReal.ofReal (w x)

namespace Window
variable {k : ℝ → ℂ} {w : ℝ → ℝ} (h : Window k w) (μ : Measure ℝ) [IsFiniteMeasure μ]

include h

theorem finite : IsFiniteMeasure (weight μ w) := by
  apply isFiniteMeasure_withDensity
  apply ne_top_of_le_ne_top (measure_ne_top μ univ)
  calc
    _ ≤ ∫⁻ _ : ℝ, (1 : ℝ≥0∞) ∂μ := lintegral_mono fun x ↦ by
      simpa only [ENNReal.ofReal_one] using ENNReal.ofReal_le_ofReal (h.le_one x)
    _ = _ := by simp

omit [IsFiniteMeasure μ] in
theorem carried {D : Set ℝ} (hd : ∀ x, w x ≠ 0 → x ∈ D) :
    ∀ᵐ x ∂weight μ w, x ∈ D := by
  apply (ae_withDensity_iff h.meas.ennreal_ofReal).mpr
  exact Eventually.of_forall fun x hx ↦ hd x (fun he ↦ hx (by simp [he]))

omit [IsFiniteMeasure μ] in
theorem integrate (g : ℝ → ℂ) :
    (∫ x, g x ∂weight μ w) = ∫ x, ↑(w x) * g x ∂μ := by
  unfold weight
  rw [integral_withDensity_eq_integral_toReal_smul h.meas.ennreal_ofReal
    (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
  simp_rw [ENNReal.toReal_ofReal (h.nonneg _), Complex.real_smul]

theorem filtered_char (t : ℝ) :
    (∫ z, k z * charFun μ (t+z)) = charFun (weight μ w) t := by
  let F (z x : ℝ) := k z * tone x (t+z)
  have hi : Integrable (Function.uncurry F) (volume.prod μ) := by
    refine (h.kernel.norm.comp_fst μ).mono' ((h.kernel.comp_fst μ).aestronglyMeasurable.mul
      (show Continuous (fun z : ℝ × ℝ ↦ tone z.2 (t+z.1)) by unfold tone; fun_prop).aestronglyMeasurable) ?_
    exact Eventually.of_forall fun z ↦ by simp only [Function.uncurry, F, norm_mul,
      norm_tone, mul_one, le_refl]
  have he (z : ℝ) : k z * charFun μ (t+z) = ∫ x, F z x ∂μ := by
    unfold F tone
    rw [charFun_apply_real, integral_const_mul]
  simp_rw [he]
  rw [integral_integral_swap hi, charFun_apply_real, h.integrate]
  apply integral_congr_ae
  refine Eventually.of_forall fun x ↦ ?_
  change (∫ z, F z x) = ↑(w x) * tone x t
  rw [← h.value, symbol, ← integral_mul_const]
  apply integral_congr_ae
  refine Eventually.of_forall fun z ↦ ?_
  simp only [F, tone, mul_assoc, ← Complex.exp_add, Complex.ofReal_add]
  ring_nf

end Window

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]

structure Flow (U : ℝ → H →L[ℂ] H) : Prop where
  zero : U 0 = 1
  add : ∀ s t, U (s+t) = U s * U t
  norm : ∀ t x, ‖U t x‖ = ‖x‖
  cont : ∀ x, Continuous fun t ↦ U t x

def smooth (U : ℝ → H →L[ℂ] H) (k : ℝ → ℂ) (x : H) : H := ∫ t, k t • U t x

namespace Flow
variable {U : ℝ → H →L[ℂ] H} (h : Flow U)
    {k : ℝ → ℂ} {w : ℝ → ℝ}

include h

omit [CompleteSpace H] in
theorem integrable (hk : Integrable k) (x : H) : Integrable (fun t ↦ k t • U t x) := by
  refine (hk.norm.mul_const ‖x‖).mono' (hk.aestronglyMeasurable.smul
    (h.cont x).aestronglyMeasurable) ?_
  exact Eventually.of_forall fun t ↦ by rw [norm_smul, h.norm]

omit [CompleteSpace H] in
theorem adj (t : ℝ) (x y : H) : ⟪U (-t) x,y⟫ = ⟪x,U t y⟫ := by
  let V : H →ₗᵢ[ℂ] H := ⟨(U t).toLinearMap, h.norm t⟩
  rw [← V.inner_map_map (U (-t) x) y]
  change ⟪U t (U (-t) x), U t y⟫ = _
  rw [← mul_apply_eq_comp, ← h.add, add_neg_cancel, h.zero, one_apply_eq_self]

theorem smooth_char (hk : Window k w) {μ : Measure ℝ} [IsFiniteMeasure μ]
    {x : H} (hm : ∀ t, charFun μ t = ⟪x,U t x⟫) (t : ℝ) :
    ⟪x,U t (smooth U k x)⟫ = charFun (weight μ w) t := by
  rw [← hk.filtered_char, smooth, ← (U t).integral_comp_comm (h.integrable hk.kernel x)]
  rw [← integral_inner ((U t).integrable_comp (h.integrable hk.kernel x))]
  simp only [hm, h.add, mul_apply_eq_comp, map_smul, inner_smul_right]

omit [CompleteSpace H] in
theorem smooth_add (hk : Integrable k) (x y : H) :
    smooth U k (x+y) = smooth U k x + smooth U k y := by
  simp only [smooth, map_add, smul_add, integral_add (h.integrable hk x) (h.integrable hk y)]

omit h [CompleteSpace H] in
theorem smooth_smul (a : ℂ) (x : H) :
    smooth U k (a • x) = a • smooth U k x := by
  simp only [smooth, map_smul, smul_comm _ a, integral_smul]

theorem smooth_band (hk : Window k w) {D : Set ℝ} (hd : ∀ x, w x ≠ 0 → x ∈ D)
    (hm : ∀ x, ∃ μ : Measure ℝ, IsFiniteMeasure μ ∧ ∀ t, charFun μ t = ⟪x,U t x⟫)
    (x y : H) : (fun t ↦ ⟪y,U t (smooth U k x)⟫) ∈ band D := by
  let b := fun u : H ↦ fun t : ℝ ↦ ⟪u,U t (smooth U k u)⟫
  have hb (u : H) : b u ∈ band D := by
    obtain ⟨μ,hμ,hc⟩ := hm u
    exact Submodule.subset_span ⟨weight μ w, hk.finite μ, hk.carried μ hd,
      funext (h.smooth_char hk hc)⟩
  have he : (fun t ↦ ⟪y,U t (smooth U k x)⟫) =
      (2 : ℂ)⁻¹ • ((b (y + x) - b y - b x) -
        Complex.I • (b (y + Complex.I • x) - b y - b (Complex.I • x))) := by
    funext t
    simp only [b, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, h.smooth_add hk.kernel, smooth_smul,
      map_smul, map_add, inner_add_left, inner_add_right, inner_smul_left, inner_smul_right, Complex.conj_I]
    ring_nf
    simp only [Complex.I_sq]
    ring
  rw [he]
  exact (band D).smul_mem _ ((band D).sub_mem
    ((band D).sub_mem ((band D).sub_mem (hb _) (hb _)) (hb _))
    ((band D).smul_mem _ ((band D).sub_mem ((band D).sub_mem (hb _) (hb _)) (hb _))))

#print axioms smooth_band
end Flow
end KiwiLean.R403.Cotlar
