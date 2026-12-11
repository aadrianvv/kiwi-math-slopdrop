import KiwiLean.Wave5_6Continuation.Chambers

namespace KiwiLean.Wave5_6.Continuation
noncomputable section
open MeasureTheory
open scoped unitInterval ENNReal BigOperators

theorem chamber_integral {n : ℕ} (f : Tape n → ℂ) (v : Equiv.Perm (Fin n) → ℂ)
    (hv : ∀ p x, x ∈ chamber p → f x = v p) :
    (∫ x, f x) = (((n.factorial:ℕ):ℝ)⁻¹ : ℝ) • ∑ p, v p := by
  classical
  have H : f =ᵐ[(volume : Measure (Tape n))]
      fun x => ∑ p, (chamber p).indicator (fun _ => v p) x := by
    filter_upwards [tape_no_ties (n:=n)] with x hx
    obtain ⟨p,hp⟩ := chamber_exists hx
    rw [hv p x hp]
    symm
    rw [Finset.sum_eq_single p,Set.indicator_of_mem hp]
    · intro q _ hn
      exact Set.indicator_of_notMem (fun h => hn (chamber_unique h hp)) _
    · simp
  rw [integral_congr_ae H]
  rw [integral_finsetSum _ (fun p _ => (integrable_const _).indicator (measurable_chamber p))]
  simp_rw [integral_indicator (measurable_chamber _),setIntegral_const,chamber_real_mass,
    Finset.smul_sum]

#print axioms chamber_integral
end
end KiwiLean.Wave5_6.Continuation
