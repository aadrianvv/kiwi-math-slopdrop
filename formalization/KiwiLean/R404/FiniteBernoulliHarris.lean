import KiwiLean.R404.FiniteBernoulliMonotoneCoupling

/-! R404: finite Harris inequality from the proved monotone
downward-condition transport. This is used to combine the three
ordinary RSW tests in a fixed strip. -/

noncomputable section

open Set MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Classical ProbabilityTheory

namespace KiwiLean.R404

def IncreasingColors {α : Type*} (S : Set (α → Bool)) : Prop :=
  ∀ ⦃old new⦄, new ∈ S → colorBelow old new → old ∈ S

theorem IncreasingColors.inter {α : Type*} {A B : Set (α → Bool)}
    (hA : IncreasingColors A) (hB : IncreasingColors B) : IncreasingColors (A ∩ B) := by
  intro old new hab h
  exact ⟨hA hab.1 h,hB hab.2 h⟩

theorem IncreasingColors.compl_downward {α : Type*} {A : Set (α → Bool)}
    (hA : IncreasingColors A) : DownwardColors Aᶜ := by
  intro old new h ha hn
  exact h (hA hn ha)

theorem finiteColorLaw_harris {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1)
    {A B : Set (α → Bool)} (hA : IncreasingColors A) (hB : IncreasingColors B) :
    (finiteColorLaw p).real A * (finiteColorLaw p).real B ≤ (finiteColorLaw p).real (A ∩ B) := by
  let μ : Measure (α → Bool) := finiteColorLaw p
  have hmA : MeasurableSet A := (Set.to_countable _).measurableSet
  have hmB : MeasurableSet B := (Set.to_countable _).measurableSet
  have hbad : μ.real (Bᶜ ∩ A) ≤ μ.real A * μ.real Bᶜ := by
    by_cases h : μ Bᶜ = 0
    · have h' : μ (Bᶜ ∩ A) = 0 := le_antisymm ((measure_mono inter_subset_left).trans_eq h) bot_le
      simp [measureReal_def,h,h']
    · obtain ⟨γ,_,h₁,h₂,hmono⟩ := finiteColorLaw_monotone_coupling p Bᶜ h hB.compl_downward
      have hh := measure_mono_ae (μ := γ)
        (s := Prod.snd ⁻¹' A) (t := Prod.fst ⁻¹' A) (hmono.mono fun _ hz hA' => hA hA' hz)
      rw [← Measure.map_apply measurable_snd hmA, ← Measure.map_apply measurable_fst hmA,h₁,h₂] at hh
      have hc : (μ[|Bᶜ]).real A ≤ μ.real A := ENNReal.toReal_mono (measure_ne_top _ _) hh
      have he : (μ[|Bᶜ]).real A * μ.real Bᶜ = μ.real (Bᶜ ∩ A) := by
        simp only [measureReal_def,← ENNReal.toReal_mul,cond_mul_eq_inter hmB.compl A μ]
      exact he ▸ mul_le_mul_of_nonneg_right hc (measureReal_nonneg (μ := μ))
  have hs : (A ∩ B) ∪ (Bᶜ ∩ A) = A := by
    ext x
    by_cases h : x ∈ B <;> simp [h]
  have hd : Disjoint (A ∩ B) (Bᶜ ∩ A) :=
    Set.disjoint_left.mpr fun _ h h' => h'.1 h.2
  have he := measureReal_union (μ := μ) hd (hmB.compl.inter hmA)
  rw [hs] at he
  have hb : μ.real Bᶜ = 1 - μ.real B := by rw [measureReal_compl hmB]; simp [μ]
  rw [hb] at hbad
  change μ.real A * μ.real B ≤ μ.real (A ∩ B)
  nlinarith

theorem finiteColorLaw_harris_three {α : Type*} [Fintype α] (p : Set.Icc (0 : ℝ) 1)
    {A B C : Set (α → Bool)} (hA : IncreasingColors A) (hB : IncreasingColors B)
    (hC : IncreasingColors C) :
    (finiteColorLaw p).real A * (finiteColorLaw p).real B * (finiteColorLaw p).real C ≤
      (finiteColorLaw p).real (A ∩ B ∩ C) :=
  (mul_le_mul_of_nonneg_right (finiteColorLaw_harris p hA hB) measureReal_nonneg).trans
    (finiteColorLaw_harris p (hA.inter hB) hC)

#print axioms finiteColorLaw_harris
#print axioms finiteColorLaw_harris_three

end KiwiLean.R404
