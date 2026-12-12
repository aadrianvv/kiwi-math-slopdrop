module

public import KiwiLean.SpeyerP2bcSupport.P2bBalancedChartTotal
public import KiwiLean.SpeyerP2bcSupport.P2bBalancedStrictTotal

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem rankTop_balanced_connected_fin {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hm : CircuitConnected M) (hc : cleanGround M) (hbal : n+2=2*M.eRank.toNat) :
    rankTop M = if ∀ X ⊂ M.E, X.Nonempty → (X.ncard : ℤ)<2*zRank M X then 1 else 0 := by
  split_ifs with h
  · obtain ⟨w₁,w₂,hgen,hgen'⟩ := chart_generic_shifts (n+2)
    have H := rankTop_balanced_euler M hg hm hc hbal w₁ w₂ hgen
    have hn (i : Fin (n+2)) : M.IsNonloop i := (hc i (hg ▸ mem_univ i)).1
    have G := strict_balanced_transversal_euler_total M hg w₁ w₂ hn hgen' hbal h
    rw [←Rat.cast_sum,G] at H
    simpa using H
  · push Not at h
    obtain ⟨X,hX,hXn,H⟩ := h
    have E : M.E.ncard=n+2 := by rw [hg,Set.ncard_univ,Nat.card_fin]
    have K : (M.E.ncard:ℤ)-2*zRank M M.E=0 := by
      rw [E]
      simp only [zRank,eRk_ground]
      omega
    exact rankTop_zero_of_crowded_proper M hm X hX hXn (by rw [K]; omega)

theorem rankTop_balanced_connected_pos_eq_one {E : Type*} [Finite E] (M : Matroid E)
    (hm : CircuitConnected M) (hc : cleanGround M) (he : M.E.Nonempty)
    (hbal : M.E.ncard=2*M.eRank.toNat) (hp : rankTop M ≠ 0) : rankTop M=1 := by
  have h2 := cleanGround_size_two hc he
  let n := M.E.ncard-2
  obtain ⟨f,hfi,hf⟩ := ground_chart_exists M n (by dsimp [n]; omega)
  let N := M.comap f
  have hg := chart_ground M f hf
  have hN := chart_circuit_connected M hm f hfi hf
  have hR := chart_rank M f hf
  have eN : n+2=2*N.eRank.toNat := by rw [hR,←hbal]; dsimp [n]; omega
  have H := rankTop_balanced_connected_fin N hg hN (chart_clean M f hfi hf hc) eN
  rw [←rankTop_chart_connected M f hfi hf hc hm] at hp ⊢
  rw [H] at hp ⊢
  split_ifs at hp ⊢
  · rfl
  · contradiction

#print axioms rankTop_balanced_connected_pos_eq_one
#print axioms rankTop_balanced_connected_fin
end KiwiLean.Speyer.Structure.Cells
