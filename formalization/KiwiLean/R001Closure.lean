import KiwiLean.R001.PeriodSpectrum

namespace KiwiLean.R001

open KiwiLean.Wave3_7 Set Finset Polynomial
noncomputable section

theorem r001_ranked_closure (d : ℕ) (hd : 0 < d) (M p : ℕ → ℕ)
    (hM : ∀ i, 0 < M i) (hTop : M (d+1) = 1)
    (hChain : ∀ j i, j ≤ i → M i ∣ M j)
    (g : ℕ → ℤ → ℚ) (symm : Bool) :
    (R001Realization d M g symm ↔ R001Eligible d M g) ∧
    ((∃ (P : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]),
      IsRationalPolytope P ∧ (interior P).Nonempty ∧
      (symm = true → (fun x : HostAxis (d-1) → ℝ ↦ -x) '' P = P) ∧
      EhrhartPresentation P (M 0) E ∧
      (∀ i ≤ d+1, LeastPeriod (fun k : ℤ ↦ (E k).coeff i) (p i)) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice P i k ↔ M i ∣ k)) ↔
      (∀ i < d, 0 < p i ∧ p i ∣ M i) ∧ p d = M d ∧ p (d+1) = 1) ∧
    ((∀ i, 0 < p i) → p (d+1) = 1 →
     let M' := suffixPeriodLCM d p
     ∃ (P : Set (HostAxis (d-1) → ℝ)) (E : ℤ → ℚ[X]),
      IsRationalPolytope P ∧ (interior P).Nonempty ∧
      (symm = true → (fun x : HostAxis (d-1) → ℝ ↦ -x) '' P = P) ∧
      EhrhartPresentation P (M' 0) E ∧
      (∀ i ≤ d+1, LeastPeriod (fun k : ℤ ↦ (E k).coeff i) (p i)) ∧
      ∀ i ≤ d+1, ∀ k : ℕ, 0 < k → (AllFacesMeetLattice P i k ↔ M' i ∣ k)) := by
  refine ⟨r001_full_characterization d hd M hM hTop hChain g symm,
    r001_fixed_index_period_spectrum d hd M p hM hTop hChain symm, ?_⟩
  intro hp hpTop
  dsimp only
  exact r001_minimal_indices_for_periods d hd p hp hpTop symm

#print axioms r001_full_characterization
#print axioms r001_fixed_index_period_spectrum
#print axioms r001_minimal_indices_for_periods
#print axioms r001_ranked_closure

end
end KiwiLean.R001
