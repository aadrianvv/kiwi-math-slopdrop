module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedOffDiagonal
public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedDiagonalWeight

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set
open scoped BigOperators Classical
variable {n : ℕ}

theorem mixed_double_localization (z : Fin (n+1) → ℝ) (hz : Function.Injective z)
    (F G : FinOrder (n+1) → ℝ) :
    ∃ d : RealZeroSum n,
      (∀ s t : FinOrder (n+1), ∀ x : RealZeroSum n,
        Disjoint (tiedSpan (orderRow s) (tiedIndices (orderRow s) x))
          (tiedSpan (orderRow t) (tiedIndices (orderRow t) (x-d)))) ∧
      (∑ s, ∑ t, F s * G t * pairPairingSum s t d z) =
       ∑ s, F s * G s * (∏ i : Fin n, (z (s i.succ)-z (s i.castSucc)))⁻¹ := by
  obtain ⟨d,tr⟩ := generic_braid_shift_exists n
  refine ⟨d,tr,?_⟩
  apply Finset.sum_congr rfl
  intro s _
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _),
    diagonal_pairing_sum s d z (transverse_shift_no_ties s d (tr s s))]
  intro t _ h
  have K : pairPairingSum s t d z = 0 := shifted_pair_offdiag s t (Ne.symm h) d (tr s t) z hz
  rw [K,mul_zero]

#print axioms mixed_double_localization
end KiwiLean.Speyer.Structure.Cells
