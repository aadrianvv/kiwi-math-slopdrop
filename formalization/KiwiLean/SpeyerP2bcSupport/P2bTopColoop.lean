module

public import KiwiLean.SpeyerP2bcSupport.P2bCrowdTop

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem rankTop_zero_of_diagonal_coloop_fin {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hm : CircuitConnected M) (hc : cleanGround M)
    (hnL : ∀ i∈M.E,M.IsNonloop i) {e : Fin (n+2)}
    (hcol : (diagonalDilworth M hnL).IsColoop e) : rankTop M = 0 := by
  let T := standardCharacters (n+2)
  have ht := standardCharacters_injective (n+2)
  obtain ⟨w₁,w₂,hgen,hgen'⟩ := chart_generic_shifts (n+2)
  let hn (j : Fin (n+2)) : M.IsNonloop j := hnL j (hg ▸ mem_univ j)
  have H := connected_exterior_zero_of_stable M hg T ht w₁ w₂ hgen ?_
  · rw [rankTop_diagonalExterior M hg hm hc T ht] at H
    exact (mul_eq_zero.mp H).resolve_left (mul_ne_zero (pow_ne_zero _ (by norm_num)) (Finset.prod_ne_zero_iff.mpr
      (fun i _ => (T i).ne_zero)))
  intro A hA hAf
  by_cases hh : ∃ j, (true,j)∈A ∧ (false,j)∈A
  · obtain ⟨j,hj,hj'⟩ := hh
    exact stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hn j) ∅ A hj hj'
  · have H0 : ∀ j, ¬ ((true,j)∈A ∧ (false,j)∈A) := fun j H => hh ⟨j,H⟩
    let S : Finset (Fin (n+2)) := Finset.univ.filter (fun j=>(true,j)∈A)
    have EA : A = Finset.univ.image (transversalLabel S) := by
      refine (chart_full_transversal A hA H0).trans ?_
      congr 1
      funext j
      simp only [S,transversalLabel,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [EA]
    exact tropical_transversal_euler_zero_of_coloop M w₁ w₂ hn hgen' hcol S

#print axioms rankTop_zero_of_diagonal_coloop_fin
end KiwiLean.Speyer.Structure.Cells
