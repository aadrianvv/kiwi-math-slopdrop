import KiwiLean.P4a.FiniteExhaustion

/-! Increasing restrictions of a countable pair of coordinate vectors
generate the full product sigma-algebra. -/
namespace KiwiLean.P4a
open MeasureTheory ProbabilityTheory Matrix Real
open scoped ENNReal
noncomputable section

def pairRestrict {ι κ : Type} (e : κ → ι) (p : (ι → ℝ) × (ι → ℝ)) :=
  Sum.elim (p.1 ∘ e) (p.2 ∘ e)

theorem pairRestrict_meas {ι κ : Type} (e : κ → ι) : Measurable (pairRestrict e) := by
  apply Measurable.of_eval
  rintro (i|i)
  · exact (measurable_pi_apply (e i)).comp measurable_fst
  · exact (measurable_pi_apply (e i)).comp measurable_snd

variable {ι : Type} {κ : ℕ → Type} {e : ∀ n, κ n → ι}

theorem pair_mono (he : ∀ n m, n ≤ m → ∀ i, ∃ j, e m j = e n i) :
    Monotone (Finite.observed (fun n ↦ pairRestrict (e n))) := by
  intro n m hnm
  let M := Finite.observed (fun k ↦ pairRestrict (e k)) m
  have hm : Measurable[M] (pairRestrict (e m)) := comap_measurable _
  apply Measurable.comap_le
  change Measurable[M] (pairRestrict (e n))
  refine Measurable.of_eval ?_
  rintro (i|i)
  · obtain ⟨j,hj⟩ := he n m hnm i
    change Measurable[M] (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.1 (e n i))
    rw [← hj]
    exact (measurable_pi_apply (.inl j)).comp hm
  · obtain ⟨j,hj⟩ := he n m hnm i
    change Measurable[M] (fun p : (ι → ℝ) × (ι → ℝ) ↦ p.2 (e n i))
    rw [← hj]
    exact (measurable_pi_apply (.inr j)).comp hm

theorem pair_generated (he : ∀ i : ι, ∃ n j, e n j = i) :
    (⨆ n, Finite.observed (fun k ↦ pairRestrict (e k)) n) =
      (inferInstance : MeasurableSpace ((ι → ℝ) × (ι → ℝ))) := by
  let M := ⨆ n, Finite.observed (fun k ↦ pairRestrict (e k)) n
  apply le_antisymm (iSup_le (fun n ↦ (pairRestrict_meas (e n)).comap_le))
  have hm (n : ℕ) : Measurable[M] (pairRestrict (e n)) :=
    (comap_measurable _).mono (le_iSup (fun k ↦ Finite.observed
      (fun r ↦ pairRestrict (e r)) k) n) le_rfl
  have hl : Measurable[M] (Prod.fst : (ι → ℝ) × (ι → ℝ) → ι → ℝ) := by
    apply Measurable.of_eval
    intro i
    obtain ⟨n,j,rfl⟩ := he i
    exact (measurable_pi_apply (.inl j)).comp (hm n)
  have hr : Measurable[M] (Prod.snd : (ι → ℝ) × (ι → ℝ) → ι → ℝ) := by
    apply Measurable.of_eval
    intro i
    obtain ⟨n,j,rfl⟩ := he i
    exact (measurable_pi_apply (.inr j)).comp (hm n)
  exact fun _ hs ↦ (hl.prodMk hr) hs

#print axioms pair_mono
#print axioms pair_generated
end
end KiwiLean.P4a
