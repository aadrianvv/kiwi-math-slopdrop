import KiwiLean.P4a.IsonormalBand
import KiwiLean.P4a.LampertiNoise

/-! Uniform anti-concentration on logarithmic windows of length at most one.
The point window is included. Countable observations use the original
isonormal variables. The interval form only requires a continuous modification. -/
namespace KiwiLean.P4a
open Set ProbabilityTheory MeasureTheory Real
open scoped RealInnerProductSpace
noncomputable section

variable {Ω ι : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

theorem corr_floor (h₀ : 0 < H) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    exp (-H)/2 ≤ corr H t := by
  have ha : exp (-H) ≤ exp (-H*t) := exp_le_exp.mpr (by nlinarith [ht.2])
  have he : 0 ≤ 1 - exp (-t) := sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr ht.1))
  have hr : (1-exp (-t))^(2*H) ≤ 1 :=
    Real.rpow_le_one he (sub_le_self _ (exp_pos _).le) (by positivity)
  have hc := mul_nonneg (exp_pos (H*t)).le (sub_nonneg.mpr hr)
  unfold corr
  linarith

theorem lamperti_weighted_band [Countable ι]
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (s : ℝ) (q : ι → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    (g : ι → ℝ) {u v : ℝ} (huv : u ≤ v) :
    P.real ({ω | ∀ i, J (lampertiLoad h₀ h₁ (s+q i)) ω ≤ g i + v} \
      {ω | ∀ i, J (lampertiLoad h₀ h₁ (s+q i)) ω ≤ g i + u}) ≤ 2*exp H*(v-u) := by
  have hb : ⟪lampertiLoad h₀ h₁ s,lampertiLoad h₀ h₁ s⟫ = 1 := by
    rw [corr_gram,sub_self,abs_zero,corr_zero h₀]
  have hs (i : ι) : exp (-H)/2 ≤
      ⟪lampertiLoad h₀ h₁ (s+q i),lampertiLoad h₀ h₁ s⟫ := by
    rw [corr_gram,add_sub_cancel_left,abs_of_nonneg (hq i).1]
    exact corr_floor h₀ (hq i)
  apply (Isonormal.level_band hJ (fun i ↦ lampertiLoad h₀ h₁ (s+q i)) hb
    (by positivity : 0 < exp (-H)/2) hs g huv).trans
  rw [exp_neg]
  field_simp
  exact le_rfl

theorem lamperti_band [Countable ι]
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (s : ℝ) (q : ι → ℝ) (hq : ∀ i, q i ∈ Icc (0:ℝ) 1)
    {u v : ℝ} (huv : u ≤ v) :
    P.real ({ω | ∀ i, J (lampertiLoad h₀ h₁ (s+q i)) ω ≤ v} \
      {ω | ∀ i, J (lampertiLoad h₀ h₁ (s+q i)) ω ≤ u}) ≤ 2*exp H*(v-u) := by
  simpa only [zero_add] using lamperti_weighted_band hJ h₀ h₁ s q hq (fun _ ↦ 0) huv

theorem lamperti_interval_band
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) {X : ℝ → Ω → ℝ}
    (hX : ∀ t, ⇑(J (lampertiLoad h₀ h₁ t)) =ᵐ[P] X t)
    (hcont : ∀ᵐ ω ∂P, Continuous (fun t ↦ X t ω)) :
    ∀ m s : ℝ, 0 ≤ s → s ≤ 1 → ∀ u v : ℝ, u ≤ v →
      P.real ({ω | ∀ t ∈ Icc m (m+s), X t ω ≤ v} \
        {ω | ∀ t ∈ Icc m (m+s), X t ω ≤ u}) ≤ 2*exp H*(v-u) := by
  intro m s _ hs u v huv
  obtain ⟨D,hc,hd,he⟩ := TopologicalSpace.exists_countable_dense_subset (Icc m (m+s))
  let _ := hc.to_subtype
  let q := fun i : D ↦ (i : ℝ)-m
  have hq (i : D) : q i ∈ Icc (0:ℝ) 1 := by
    obtain ⟨h,h'⟩ := hd i.property
    exact ⟨sub_nonneg.mpr h,by unfold q; linarith⟩
  have hr : ∀ᵐ ω ∂P, ∀ b : ℝ, (∀ t ∈ Icc m (m+s), X t ω ≤ b) ↔
      (∀ i, J (lampertiLoad h₀ h₁ (m+q i)) ω ≤ b) := by
    filter_upwards [hcont,ae_all_iff.mpr (fun i : D ↦ hX (m+q i))] with ω hω h
    intro b
    have hi (i : D) : J (lampertiLoad h₀ h₁ (m+q i)) ω = X i ω := by
      exact (h i).trans (by rw [show m + q i = i by unfold q; ring])
    simp only [hi]
    refine ⟨fun h i ↦ h i (hd i.property),?_⟩
    intro h t ht
    have hf : IsClosed {z : ℝ | X z ω ≤ b} := isClosed_le hω continuous_const
    exact closure_minimal (show D ⊆ {z : ℝ | X z ω ≤ b} from
      fun x hx ↦ h ⟨x,hx⟩) hf (he ht)
  refine le_trans (le_of_eq (measureReal_congr ?_)) (lamperti_band hJ h₀ h₁ m q hq huv)
  filter_upwards [hr] with ω hω
  simp only [mem_sdiff,mem_ofPred_eq,hω]

#print axioms lamperti_weighted_band
#print axioms lamperti_band
#print axioms lamperti_interval_band
end
end KiwiLean.P4a
