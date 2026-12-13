import KiwiLean.P4a.LampertiBand

/-! The closed band for the actual supremum, including an interval of
length zero. No choice of a maximizing time as a random variable is necessary. -/
namespace KiwiLean.P4a
open Set ProbabilityTheory MeasureTheory Real
noncomputable section

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

theorem lamperti_sup_band
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) {X : ℝ → Ω → ℝ}
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (m : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {u v : ℝ} (huv : u ≤ v) :
    P.real {ω | sSup ((fun t ↦ X t ω) '' Icc m (m+s)) ∈ Icc u v} ≤ 2*exp H*(v-u) := by
  let _ := (hJ 0).hasGaussianLaw.isProbabilityMeasure
  let A := {ω | sSup ((fun t ↦ X t ω) '' Icc m (m+s)) ∈ Icc u v}
  have bound (w : ℝ) (hw : w < u) : P.real A ≤ 2*exp H*(v-w) := by
    refine le_trans ?_
      (lamperti_interval_band hJ h₀ h₁ hX hcont m s hs.1 hs.2 w v (hw.le.trans huv))
    apply ENNReal.toReal_mono (measure_ne_top P _)
    apply measure_mono_ae
    filter_upwards [hcont] with ω hω
    rintro ⟨hl,hr⟩
    constructor
    · intro t ht
      exact (le_csSup (isCompact_Icc.bddAbove_image hω.continuousOn)
        (mem_image_of_mem (fun t ↦ X t ω) ht)).trans hr
    · intro h
      have hn : (Icc m (m+s)).Nonempty := nonempty_Icc.mpr (le_add_of_nonneg_right hs.1)
      refine hw.not_ge (hl.trans (csSup_le (hn.image _) ?_))
      rintro _ ⟨t,ht,rfl⟩
      exact h t ht
  change P.real A ≤ _
  by_contra! h
  let e := (P.real A - 2*exp H*(v-u))/(4*exp H)
  have he : 0 < e := div_pos (sub_pos.mpr h) (by positivity)
  have he' : e*(4*exp H) = P.real A - 2*exp H*(v-u) :=
    div_mul_cancel₀ _ (by positivity)
  have hb := bound (u-e) (sub_lt_self _ he)
  linarith

theorem lamperti_sup_near_zero
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) {X : ℝ → Ω → ℝ}
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω))
    (m : ℝ) {s : ℝ} (hs : s ∈ Icc (0:ℝ) 1) {η : ℝ} (hη : 0 ≤ η) :
    P.real {ω | |sSup ((fun t ↦ X t ω) '' Icc m (m+s))| ≤ η} ≤ 4*exp H*η := by
  simpa only [abs_le,mem_Icc,show 2*exp H*(η - -η) = 4*exp H*η by ring] using
    lamperti_sup_band hJ h₀ h₁ hX hcont m hs (neg_le_self hη)

#print axioms lamperti_sup_band
#print axioms lamperti_sup_near_zero
end
end KiwiLean.P4a
