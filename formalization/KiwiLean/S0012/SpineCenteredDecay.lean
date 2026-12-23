import KiwiLean.S0012.SpineIIDCentered
import KiwiLean.S0012.SpineLaplace
import KiwiLean.S0012.SpineL2Real

/-! Uniform centered decay for every measurable square-integrable test
supported on a bounded-W set. The actual Galton-Watson conditional forest
and the actual depth average enter through the exact finite iid estimates. -/
namespace KiwiLean.S0012
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology MeasureTheory Classical BigOperators
noncomputable section
variable (ν : Measure ℕ) [IsProbabilityMeasure ν]

theorem spine_energy_withDensity (w g : Tree→ℝ) (hw : Measurable w) (hg : Measurable g)
    (hWp : ∀ T,0≤w T) :
    (∫⁻ T,ENNReal.ofReal ((g T)^2) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)))=
      ∫⁻ T,ENNReal.ofReal (w T*(g T)^2) ∂gw ν := by
  rw [spineLaw,lintegral_withDensity_eq_lintegral_mul (gw ν) hw.ennreal_ofReal (hg.pow_const 2).ennreal_ofReal]
  apply lintegral_congr
  intro T
  exact (ENNReal.ofReal_mul (hWp T)).symm

theorem bounded_centered_spine_energy
    (w : Tree→ℝ) (hw : Measurable w) (hWp : ∀ T,0≤w T)
    (hwp : ∀ᵐ T ∂gw ν,0<w T)
    (m : ℝ) (hm : 1<m)
    (hSum : ∀ n,∀ᵐ T ∂gw ν,generationTestReal T n w=m^n*w T) :
    ∃ C : ℝ≥0∞, C≠∞ ∧ ∀ (R : ℝ) (_hR : 0≤R) (g : Tree→ℝ) (_hg : Measurable g),
      (∀ T,R<w T→g T=0) →
      MemLp g 2 (spineLaw ν (fun U=>ENNReal.ofReal (w U))) →
      (∫ T,w T*g T ∂gw ν=0) →
      ∀ n : ℕ,
      (∫⁻ T,ENNReal.ofReal ((spineAverageReal w g n T)^2) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U)))
      ≤ ENNReal.ofReal ((m^n)⁻¹)*C*(ENNReal.ofReal R+1)*
          (∫⁻ T,ENNReal.ofReal ((g T)^2) ∂spineLaw ν (fun U=>ENNReal.ofReal (w U))) := by
  obtain ⟨r,hr,hr',hLaplace⟩:=positive_weight_laplace (gw ν) w hw hwp
  -- Extract the denominator constants once, independently of g and R.
  obtain ⟨β,C₀,hβ,hC₀,hTail⟩:=lower_tail_scalar_uniform r hr hr'
  -- iid_centered_quotient_bound will be refactored to take these explicit
  -- constants, so its output is independent of every test function.
  let Q:=spineLaw ν (fun U=>ENNReal.ofReal (w U))
  refine ⟨ENNReal.ofReal (β⁻¹+C₀),ENNReal.ofReal_ne_top,?_⟩
  intro R hR g hg hSupp hgLp hmean n
  let B:=∫⁻ T,ENNReal.ofReal ((g T)^2) ∂Q
  let V:=ENNReal.ofReal R*B
  have Bfin : B≠∞ := by
    unfold B
    rw [←ofReal_integral_eq_lintegral_ofReal hgLp.integrable_sq (ae_of_all _ fun _=>sq_nonneg _)]
    exact ENNReal.ofReal_ne_top
  have hB : ∫⁻ T,ENNReal.ofReal (w T*(g T)^2) ∂gw ν=B :=
    (spine_energy_withDensity ν w g hw hg hWp).symm
  have hVar : ∫⁻ T,ENNReal.ofReal ((w T*g T)^2) ∂gw ν≤V := by
    unfold V
    have hf : Measurable (fun T=>ENNReal.ofReal (w T*(g T)^2)) := (hw.mul (hg.pow_const 2)).ennreal_ofReal
    rw [←hB,←lintegral_const_mul _ hf]
    apply lintegral_mono
    intro T
    change ENNReal.ofReal ((w T*g T)^2)≤ENNReal.ofReal R*ENNReal.ofReal (w T*(g T)^2)
    rw [←ENNReal.ofReal_mul hR]
    apply ENNReal.ofReal_le_ofReal
    by_cases h : R<w T
    · simp [hSupp T h]
    · have hWle := le_of_not_gt h
      rw [mul_pow]
      nlinarith [mul_nonneg (mul_nonneg (hWp T) (sub_nonneg.mpr hWle)) (sq_nonneg (g T))]
  have hLp : MemLp (fun T=>w T*g T) 2 (gw ν) := by
    apply (memLp_two_iff_integrable_sq (hw.mul hg).aestronglyMeasurable).mpr
    refine ⟨((hw.mul hg).pow_const 2).aestronglyMeasurable,?_⟩
    exact (hasFiniteIntegral_iff_ofReal (ae_of_all _ fun _=>sq_nonneg _)).mpr
      (lt_top_iff_ne_top.mpr (ne_top_of_le_ne_top (ENNReal.mul_ne_top ENNReal.ofReal_ne_top Bfin) hVar))
  have HB : ∀ A : Finset Address, ∫⁻ X,weightedQuotient A w g X ∂Measure.infinitePi (fun _ : A=>gw ν) ≤
      ENNReal.ofReal (β⁻¹+C₀)*(V+B) :=
    iid_centered_quotient_bound_explicit ν w g hw hg hWp hwp hLp hmean V B hVar hB.le
      r hr hr' hLaplace β C₀ hβ hC₀ hTail
  have H := spine_centered_transfer ν w g hw hg m (zero_lt_one.trans hm) n hwp (hSum n)
    (ENNReal.ofReal (β⁻¹+C₀)*(V+B)) (fun A _=>HB A)
  refine H.trans_eq ?_
  have E : V+B=(ENNReal.ofReal R+1)*B := by unfold V; rw [add_mul,one_mul]
  rw [E]
  change ENNReal.ofReal ((m^n)⁻¹)*(ENNReal.ofReal (β⁻¹+C₀)*((ENNReal.ofReal R+1)*B))=_
  rw [←mul_assoc,←mul_assoc]

#print axioms spine_energy_withDensity
#print axioms bounded_centered_spine_energy
end
end KiwiLean.S0012
