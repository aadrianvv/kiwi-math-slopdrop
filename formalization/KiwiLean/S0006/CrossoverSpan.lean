import KiwiLean.S0006.CrossoverDirectionLaw

/-! Literal equality of the span of physical samples and the span of their
slope-direction normalized columns. -/
namespace KiwiLean.S0006
open Set WithLp
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]
  [FiniteDimensional ℝ F] [MeasurableSpace F] [BorelSpace F] [Nontrivial F]
set_option linter.unusedSectionVars false

noncomputable def slopeDirectionColumn (p : ℝ × F) : WithLp 2 (ℝ × F) :=
  toLp 2 (sampleSlope p,radialDirection p.2)

lemma physical_column_eq_smul (p : ℝ × F) (hp : p.2≠0) :
    toLp 2 p = ‖p.2‖ • slopeDirectionColumn p := by
  have hn := norm_ne_zero_iff.mpr hp
  rw [slopeDirectionColumn,← WithLp.toLp_smul]
  congr 1
  apply Prod.ext
  · change p.1=‖p.2‖*(p.1/‖p.2‖)
    field_simp [hn]
  · change p.2=‖p.2‖ • ((‖p.2‖⁻¹:ℝ) • p.2)
    rw [smul_smul,mul_inv_cancel₀ hn,one_smul]

theorem physical_samples_span_eq {ι : Type*} (p : ι → ℝ × F)
    (hp : ∀ i, (p i).2≠0) :
    Submodule.span ℝ (range (fun i => toLp 2 (p i))) =
      Submodule.span ℝ (range (fun i => slopeDirectionColumn (p i))) := by
  apply le_antisymm
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    change toLp 2 (p i) ∈ Submodule.span ℝ (range (fun i => slopeDirectionColumn (p i)))
    rw [physical_column_eq_smul (p i) (hp i)]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))
  · apply Submodule.span_le.mpr
    rintro x ⟨i,rfl⟩
    have H := congrArg (fun y : WithLp 2 (ℝ × F) => ((‖(p i).2‖⁻¹:ℝ) • y))
      (physical_column_eq_smul (p i) (hp i))
    rw [smul_smul,inv_mul_cancel₀ (norm_ne_zero_iff.mpr (hp i)),one_smul] at H
    change slopeDirectionColumn (p i) ∈ Submodule.span ℝ (range (fun i => toLp 2 (p i)))
    rw [←H]
    exact Submodule.smul_mem _ _ (Submodule.subset_span (mem_range_self i))

#print axioms crossover_actual_body_direction_independent
#print axioms physical_samples_span_eq
end KiwiLean.S0006
