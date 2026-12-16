import KiwiLean.R192.StableAtomicVolumeProduct
import KiwiLean.R192.OppositeMomentTonelli
import KiwiLean.R192.StrictOppositeMoments

/-! # The finite-atomic volume bound from the one remaining mixed-moment input -/

namespace KiwiLean.R192.AtomicVolumeFromMixedBound

open Matrix MeasureTheory ProbabilityTheory
open KiwiLean.R192.AtomicGaugeDerivatives KiwiLean.R192.AtomicPolarChangeOfVariables
  KiwiLean.R192.GaussianLaplaceMixture KiwiLean.R192.StableAtomicMatrix
  KiwiLean.R192.StableAtomicVolumeProduct KiwiLean.R192.PositiveStableLaw
  KiwiLean.R192.OppositeMomentTonelli
open scoped ENNReal BigOperators
noncomputable section
variable {n : ℕ} {ι : Type*} [Fintype ι]

private theorem expectation_rpow_pull {X : Type*} [MeasurableSpace X]
    (μ : Measure X) [IsProbabilityMeasure μ] (f : X → ℝ≥0∞) (mf : Measurable f) :
    (∫⁻ z : X × X, f z.1 ∂μ.prod μ) = ∫⁻ s, f s ∂μ := by
  have h : MeasurePreserving (Prod.fst : X × X → X) (μ.prod μ) μ := measurePreserving_fst
  calc
    _ = ∫⁻ s, f s ∂Measure.map (Prod.fst : X × X → X) (μ.prod μ) :=
      (lintegral_map mf h.measurable).symm
    _ = _ := by rw [h.map_eq]

set_option maxHeartbeats 1300000 in
theorem atomic_volume_bound_of_mixed3 [Nonempty (Fin n)] [Nonempty ι] [DecidableEq ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α : ℝ} (hα : 1 / 2 < α) (hα₁ : α < 1)
    (input : MixedBound3 α (atomicMatrix a ∘ Prod.fst) (atomicMatrix a ∘ Prod.snd)
      ((Measure.pi (fun _ : ι => stableLaw α)).prod (Measure.pi (fun _ : ι => stableLaw α)))) :
    let p := 2 * α
    let q := p / (p - 1)
    let B := 1 / (α * Real.sin (Real.pi * ((1 / 2) / α)))
    ENNReal.ofReal ((Real.pi * (p * (p - 1) / α) * B) ^ n) ≤
      (ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / p)) *
        volume {x : Euclidean n | potential p a x < 1}) *
      (ENNReal.ofReal (p ^ n * Real.Gamma (1 + (n : ℝ) / q)) *
        volume {x : Euclidean n | polarPotential p a x < 1}) := by
  intro p q B
  let μ := Measure.pi (fun _ : ι => stableLaw α)
  let S := atomicMatrix a ∘ (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))
  let T := atomicMatrix a ∘ (Prod.snd : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))
  have hp : 1 < 2 * α := by linarith
  have hα0 : 0 < α := by linarith
  have mA := measurable_atomicMatrix a
  have mpA : ∀ᵐ s ∂μ, (atomicMatrix a s).PosDef := by
    filter_upwards [stable_atomic_aepos (ι := ι) hα0 hα₁] with s hs
    exact atomicMatrix_posDef a s hs (KiwiLean.R192.StableAtomicPolarVolume.coordinate_range_span a span)
  have hf : MeasurePreserving (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)) (μ.prod μ) μ :=
    measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)) (μ.prod μ) μ :=
    measurePreserving_snd
  have mS : Measurable S := mA.comp measurable_fst
  have mT : Measurable T := mA.comp measurable_snd
  have pS : ∀ᵐ z ∂μ.prod μ, (S z).PosDef := hf.quasiMeasurePreserving.ae mpA
  have pT : ∀ᵐ z ∂μ.prod μ, (T z).PosDef := hs.quasiMeasurePreserving.ae mpA
  have indep : IndepFun S T (μ.prod μ) := indepFun_prod (X := atomicMatrix a) (Y := atomicMatrix a) mA mA
  have same : IdentDistrib S T (μ.prod μ) (μ.prod μ) := by
    refine ⟨mS.aemeasurable, mT.aemeasurable, ?_⟩
    change Measure.map (atomicMatrix a ∘ (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))) (μ.prod μ) =
      Measure.map (atomicMatrix a ∘ (Prod.snd : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))) (μ.prod μ)
    rw [← Measure.map_map mA hf.measurable, ← Measure.map_map mA hs.measurable, hf.map_eq, hs.map_eq]
  have mo := opposite_moment_bound mS mT pS pT indep same (β := (1 / 2 : ℝ))
    (by norm_num) hα hα₁.le input
  have mero (b : ℝ) : Measurable (fun s : ι → ℝ => ENNReal.ofReal ((atomicMatrix a s).det ^ b)) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.matrix_det.measurable.comp mA).pow_const b)
  change ENNReal.ofReal ((Real.sin (Real.pi * (1 / 2)) /
      (α * Real.sin (Real.pi * ((1 / 2) / α)))) ^ n) ≤
    (∫⁻ z : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal ((atomicMatrix a z.1).det ^ (1 / 2 : ℝ)) ∂μ.prod μ) *
    (∫⁻ z : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal ((atomicMatrix a z.1).det ^ (-(1 / 2) : ℝ)) ∂μ.prod μ) at mo
  rw [expectation_rpow_pull μ _ (mero _), expectation_rpow_pull μ _ (mero _),
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at mo
  have invEq : (∫⁻ s, ENNReal.ofReal ((atomicMatrix a s).det ^ (-(1 / 2) : ℝ)) ∂μ) =
      ∫⁻ s, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [mpA] with s hpd
    rw [Real.rpow_neg hpd.det_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [invEq] at mo
  simp_rw [← Real.sqrt_eq_rpow] at mo
  have hsin : 0 < Real.sin (Real.pi * ((1 / 2) / α)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · exact (mul_lt_mul_of_pos_left ((div_lt_one hα0).mpr hα) Real.pi_pos).trans_eq (mul_one _)
  apply atomic_volume_product_of_moments a nonzero span hα0 hα₁ hp (by
    exact one_div_nonneg.mpr (mul_pos hα0 hsin).le)
  simpa [B, mul_comm] using mo

/- A genuine strict Eq. (3) yields a strict volume comparison for the same atomic body. -/
set_option maxHeartbeats 1300000 in
theorem atomic_volume_strict_of_mixed3 [Nonempty (Fin n)] [Nonempty ι] [DecidableEq ι]
    (a : ι → Euclidean n) (nonzero : ∀ i, a i ≠ 0)
    (span : Submodule.span ℝ (Set.range a) = ⊤) {α : ℝ} (hα : 1 / 2 < α) (hα₁ : α < 1)
    (input : MixedBound3 α (atomicMatrix a ∘ Prod.fst) (atomicMatrix a ∘ Prod.snd)
      ((Measure.pi (fun _ : ι => stableLaw α)).prod (Measure.pi (fun _ : ι => stableLaw α))))
    (i j : Fin n) (hij : i ≠ j)
    (strict : ∀ r : Fin n → ℝ, (∀ l, 0 < r l) → r i ≠ r j →
      R192.OppositeMomentKernel.splitMass α r <
      ∫ w : (ι → ℝ) × (ι → ℝ),
        R192.OppositeMomentKernel.anchorMixed (atomicMatrix a w.1) (atomicMatrix a w.2) r
        ∂(Measure.pi (fun _ : ι => stableLaw α)).prod (Measure.pi (fun _ : ι => stableLaw α))) :
    let p := 2 * α
    let q := p / (p - 1)
    let B := 1 / (α * Real.sin (Real.pi * ((1 / 2) / α)))
    ENNReal.ofReal ((Real.pi * (p * (p - 1) / α) * B) ^ n) <
      (ENNReal.ofReal (Real.Gamma (1 + (n : ℝ) / p)) *
        volume {x : Euclidean n | potential p a x < 1}) *
      (ENNReal.ofReal (p ^ n * Real.Gamma (1 + (n : ℝ) / q)) *
        volume {x : Euclidean n | polarPotential p a x < 1}) := by
  intro p q B
  let μ := Measure.pi (fun _ : ι => stableLaw α)
  let S := atomicMatrix a ∘ (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))
  let T := atomicMatrix a ∘ (Prod.snd : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))
  have hp : 1 < 2 * α := by linarith
  have hα0 : 0 < α := by linarith
  have mA := measurable_atomicMatrix a
  have mpA : ∀ᵐ s ∂μ, (atomicMatrix a s).PosDef := by
    filter_upwards [stable_atomic_aepos (ι := ι) hα0 hα₁] with s hs
    exact atomicMatrix_posDef a s hs (KiwiLean.R192.StableAtomicPolarVolume.coordinate_range_span a span)
  have hf : MeasurePreserving (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)) (μ.prod μ) μ :=
    measurePreserving_fst
  have hs : MeasurePreserving (Prod.snd : (ι → ℝ) × (ι → ℝ) → (ι → ℝ)) (μ.prod μ) μ :=
    measurePreserving_snd
  have mS : Measurable S := mA.comp measurable_fst
  have mT : Measurable T := mA.comp measurable_snd
  have pS : ∀ᵐ z ∂μ.prod μ, (S z).PosDef := hf.quasiMeasurePreserving.ae mpA
  have pT : ∀ᵐ z ∂μ.prod μ, (T z).PosDef := hs.quasiMeasurePreserving.ae mpA
  have indep : IndepFun S T (μ.prod μ) := indepFun_prod (X := atomicMatrix a) (Y := atomicMatrix a) mA mA
  have same : IdentDistrib S T (μ.prod μ) (μ.prod μ) := by
    refine ⟨mS.aemeasurable, mT.aemeasurable, ?_⟩
    change Measure.map (atomicMatrix a ∘ (Prod.fst : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))) (μ.prod μ) =
      Measure.map (atomicMatrix a ∘ (Prod.snd : (ι → ℝ) × (ι → ℝ) → (ι → ℝ))) (μ.prod μ)
    rw [← Measure.map_map mA hf.measurable, ← Measure.map_map mA hs.measurable, hf.map_eq, hs.map_eq]
  have mo := StrictOppositeMoments.opposite_moment_strict mS mT pS pT indep same (β := (1 / 2 : ℝ))
    (by norm_num) hα hα₁.le input i j hij strict
  have mero (b : ℝ) : Measurable (fun s : ι → ℝ => ENNReal.ofReal ((atomicMatrix a s).det ^ b)) :=
    ENNReal.measurable_ofReal.comp ((continuous_id.matrix_det.measurable.comp mA).pow_const b)
  change ENNReal.ofReal ((Real.sin (Real.pi * (1 / 2)) /
      (α * Real.sin (Real.pi * ((1 / 2) / α)))) ^ n) <
    (∫⁻ z : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal ((atomicMatrix a z.1).det ^ (1 / 2 : ℝ)) ∂μ.prod μ) *
    (∫⁻ z : (ι → ℝ) × (ι → ℝ), ENNReal.ofReal ((atomicMatrix a z.1).det ^ (-(1 / 2) : ℝ)) ∂μ.prod μ) at mo
  rw [expectation_rpow_pull μ _ (mero _), expectation_rpow_pull μ _ (mero _),
    show Real.pi * (1 / 2) = Real.pi / 2 by ring, Real.sin_pi_div_two] at mo
  have invEq : (∫⁻ s, ENNReal.ofReal ((atomicMatrix a s).det ^ (-(1 / 2) : ℝ)) ∂μ) =
      ∫⁻ s, ENNReal.ofReal (1 / Real.sqrt (atomicMatrix a s).det) ∂μ := by
    apply lintegral_congr_ae
    filter_upwards [mpA] with s hpd
    rw [Real.rpow_neg hpd.det_pos.le, ← Real.sqrt_eq_rpow, one_div]
  rw [invEq] at mo
  simp_rw [← Real.sqrt_eq_rpow] at mo
  have hsin : 0 < Real.sin (Real.pi * ((1 / 2) / α)) := by
    apply Real.sin_pos_of_pos_of_lt_pi
    · positivity
    · exact (mul_lt_mul_of_pos_left ((div_lt_one hα0).mpr hα) Real.pi_pos).trans_eq (mul_one _)
  apply atomic_volume_product_strict_of_moments a nonzero span hα0 hα₁ hp (by
    exact one_div_nonneg.mpr (mul_pos hα0 hsin).le)
  simpa [B, mul_comm] using mo

end
end KiwiLean.R192.AtomicVolumeFromMixedBound
