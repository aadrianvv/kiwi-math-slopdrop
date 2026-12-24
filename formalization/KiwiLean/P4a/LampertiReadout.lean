import KiwiLean.P4a.CausalShift
import KiwiLean.P4a.PairedDensity

/-! A single measurable function of the stationary state recovers the
Lamperti output at each deterministic time, in both ranges of H. -/
namespace KiwiLean.P4a
open Set MeasureTheory ProbabilityTheory Filter
noncomputable section

abbrev MixedSpace := ((ℕ ⊕ Unit) → ℝ) × ((ℕ ⊕ Unit) → ℝ)

variable {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω}
    {J : Paired →ₗᵢ[ℝ] (Lp ℝ 2 P)} {H : ℝ}

theorem ordinary_readout (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hh : H ≤ 1/2) :
    ∃ g : (ℕ → ℝ) → ℝ, Measurable g ∧ ∀ s : ℝ,
      ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] g ∘ state (J.comp driveL) (ordinaryState h₀ hh) s := by
  simp only [lampertiLoad,dite_eq_left hh]
  exact (ordinary_predicts _ h₀ hh).read (branch_law hJ driveL)

theorem paired_readout (hJ : ∀ x, HasLaw ⇑(J x) (gaussianReal 0 (‖x‖₊^2)) P)
    (h₀ : 0 < H) (h₁ : H < 1) (hh : 1/2 < H) :
    ∃ g : MixedSpace → ℝ, Measurable g ∧ ∀ s : ℝ,
      ⇑(J (lampertiLoad h₀ h₁ s)) =ᵐ[P] g ∘ pairedState J hh h₁ s := by
  obtain ⟨f,hf,he⟩ := (slow_predicts _ hh h₁ h₀ h₁.le
    (show (0:ℝ) < 1/2 by norm_num)).read (branch_law hJ driveL)
  obtain ⟨g,hg,hg'⟩ := (slow_predicts _ hh h₁ (sub_pos.mpr h₁)
    (sub_le_self 1 h₀.le) h₀).read (branch_law hJ driveR)
  refine ⟨fun z ↦ f z.1 + g z.2,(hf.comp measurable_fst).add (hg.comp measurable_snd),fun s ↦ ?_⟩
  rw [mixed_read J h₀ h₁ hh s]
  exact (Lp.coeFn_add _ _).trans ((he s).add (hg' s))

#print axioms ordinary_readout
#print axioms paired_readout
end
end KiwiLean.P4a
