import KiwiLean.P4a.PriorTilt
import KiwiLean.P4a.ShiftKilling

/-! A nonzero nonnegative L² prehistory weight for the initial law
of the killed evolution. The same weight works at all positive horizons. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter Real Isonormal
open scoped ENNReal RealInnerProductSpace
noncomputable section

variable {Ω S ι : Type} [MeasurableSpace Ω] [MeasurableSpace S] {P : Measure Ω}
    [IsProbabilityMeasure P] {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ} {h₀ : 0 < H} {h₁ : H < 1}
    {Z : ℝ → Ω → S} {g : S → ℝ} [Countable ι]

theorem InitialMode.start (h : InitialMode J h₀ h₁ Z)
    (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (hg : Measurable g) (he : ∀ s, ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] g ∘ Z s)
    (p : ι → ℝ) (hp : ∀ i, p i ≤ 0) {i₀ : ι} (hz : p i₀ = 0)
    (hpos : 0 < P {ω | ∀ i, J (lampertiLoad h₀ h₁ (p i)) ω ≤ exp (-(H*p i))}) :
    ∃ W : Prior S → ℝ, Measurable W ∧ MemLp (fun ω ↦ W (prior Z 0 ω)) 2 P ∧
      (∀ᵐ ω ∂P, 0 ≤ W (prior Z 0 ω)) ∧ (0 < ∫ ω, W (prior Z 0 ω) ∂P) ∧
      (∀ᵐ ω ∂P, W (prior Z 0 ω) ≠ 0 → Z 0 ω ∈ negative g) ∧
      ∀ t > 0, P {ω | (∀ i, J (lampertiLoad h₀ h₁ (p i)) ω ≤ exp (-(H*p i))) ∧
        (∀ j, J (lampertiLoad h₀ h₁ (grid t j)) ω ≤ exp (-(H*grid t j)))} =
        ∫⁻ ω in window Z g (grid t) 0, ENNReal.ofReal (W (prior Z 0 ω)) ∂P := by
  obtain ⟨W,hW,hn,hi,hs,hw⟩ := h.prior_tilt hJ hg he p hp hz
  have hn' : 0 ≤ᵐ[P] fun ω ↦ W (prior Z 0 ω) := Eventually.of_forall fun _ ↦ hn _
  refine ⟨W,hW,hi,hn',?_,?_,fun t ht ↦ hw (grid t) (fun j ↦ (grid_mem ht.le j).1)⟩
  · have h' := hw (fun _ : Empty ↦ 0) (fun _ ↦ le_rfl)
    simp only [IsEmpty.forall_iff,and_true,window,ofPred_true,Measure.restrict_univ] at h'
    rw [← ofReal_integral_eq_lintegral_ofReal (hi.integrable (by norm_num)) hn'] at h'
    exact ENNReal.ofReal_pos.mp (hpos.trans_eq h')
  have hn₀ : ‖lampertiLoad h₀ h₁ 0‖ = 1 := by
    rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one,← real_inner_self_eq_norm_sq,corr_gram,
      sub_self,abs_zero,corr_zero h₀,one_pow]
  have hl := standard_coord hJ hn₀
  have hb : ∀ᵐ ω ∂P, J (lampertiLoad h₀ h₁ 0) ω ≠ 0 := by
    apply ae_of_ae_map hl.aemeasurable (p := fun y ↦ y ≠ 0)
    rw [hl.map_eq]
    let _ : NullSingletonClass (gaussianReal 0 1) := nullSingletonClass_gaussianReal one_ne_zero
    rw [ae_iff]
    simp
  filter_upwards [hb,he 0] with ω hb' he' hw'
  exact lt_of_le_of_ne (hs ω hw') (fun hz' ↦ hb' (he'.trans hz'))

#print axioms InitialMode.start
end
end KiwiLean.P4a
