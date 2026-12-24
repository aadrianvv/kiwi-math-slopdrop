import KiwiLean.P4a.CameronEnvelope
import KiwiLean.P4a.TiltHolder

/-! A uniform lower comparison for arbitrary observation events that
admit paths below a given decaying barrier. In particular no regularity of
a discrete barrier, or positivity of a moving transition kernel, is needed. -/
namespace KiwiLean.P4a
open Set ProbabilityTheory MeasureTheory Filter Real
open scoped RealInnerProductSpace
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H C ε : ℝ} {X : ℝ → Ω → ℝ}

theorem lamperti_tilt_lower
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hC : 0 < C) (hε : 0 < ε)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (r : ℝ) (hr : 1 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, ∀ g : ℝ → ℝ, Continuous g → ∀ A : Set Ω,
      (∀ᵐ ω ∂P, (∀ t ∈ Icc 0 T, X t ω ≤ g t - C*exp (-ε*t)) → ω ∈ A) →
      P.real {ω | ∀ t ∈ Icc 0 T, X t ω ≤ g t} ≤ K*(P.real A)^(1-1/r) := by
  let _ := (hJ 0).hasGaussianLaw.isProbabilityMeasure
  obtain ⟨b,hb,a,ha⟩ := cameron_envelope h₀ h₁ hC hε
  obtain ⟨K,hK,ht⟩ := Isonormal.tilt_tests hJ hb a r hr
  refine ⟨K,hK,?_⟩
  intro T g hg A hA
  obtain ⟨D,hc,hd,he⟩ := TopologicalSpace.exists_countable_dense_subset (Icc 0 T)
  let _ := hc.to_subtype
  let u := fun i : D ↦ lampertiLoad h₀ h₁ (i:ℝ)
  let f := fun t : ℝ ↦ g t - C*exp (-ε*t)
  have hy : ∀ᵐ ω ∂P, ∀ i : D, J (u i) ω = X i ω :=
    ae_all_iff.mpr (fun i ↦ hX i)
  have h₁' : P.real {ω | ∀ t ∈ Icc 0 T, X t ω ≤ g t} ≤
      P.real {ω | ∀ i, J (u i) ω - a*⟪u i,b⟫ ≤ f i} := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hy] with ω hω h i
    rw [hω i]
    exact sub_le_sub (h i (hd i.property)) (ha i (hd i.property).1)
  have h₂ : P.real {ω | ∀ i, J (u i) ω ≤ f i} ≤ P.real A := by
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hy,hcont,hA] with ω hω hw ha' h
    apply ha'
    intro t ht
    have hf : Continuous f := hg.sub (by fun_prop)
    have hcl : IsClosed {z : ℝ | X z ω ≤ f z} := isClosed_le hw hf
    apply closure_minimal _ hcl (he ht)
    intro z hz
    exact (hω ⟨z,hz⟩).symm.trans_le (h ⟨z,hz⟩)
  have hh : 0 ≤ 1 - 1/r :=
    sub_nonneg.mpr ((div_le_iff₀ (zero_lt_one.trans hr)).mpr (by linarith))
  exact (h₁'.trans (ht u (fun i ↦ f i))).trans
    (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow measureReal_nonneg h₂ hh) hK.le)

theorem moving_level_compare
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hC : 0 ≤ C) (hε : 0 < ε)
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) (r : ℝ) (hr : 1 < r) :
    ∃ K : ℝ, 0 < K ∧ ∀ T : ℝ, ∀ A : Set Ω,
      (∀ᵐ ω ∂P, (∀ t ∈ Icc 0 T, X t ω ≤ -C*exp (-ε*t)) → ω ∈ A) →
      P.real {ω | ∀ t ∈ Icc 0 T, X t ω ≤ exp (-H*t)} ≤ K*(P.real A)^(1-1/r) := by
  obtain ⟨K,hK,ht⟩ := lamperti_tilt_lower hJ h₀ h₁
    (by linarith : 0 < C+1) (lt_min h₀ hε) hX hcont r hr
  refine ⟨K,hK,fun T A hA ↦ ht T (fun t ↦ exp (-H*t)) (by fun_prop) A ?_⟩
  filter_upwards [hA] with ω hω h
  apply hω
  intro t ht
  have he : exp (-H*t) ≤ exp (-min H ε*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_left _ _)) ht.1)
  have hf : exp (-ε*t) ≤ exp (-min H ε*t) :=
    exp_le_exp.mpr (mul_le_mul_of_nonneg_right (neg_le_neg (min_le_right _ _)) ht.1)
  linarith only [h t ht,he,mul_le_mul_of_nonneg_left hf hC]

#print axioms lamperti_tilt_lower
#print axioms moving_level_compare
end
end KiwiLean.P4a
