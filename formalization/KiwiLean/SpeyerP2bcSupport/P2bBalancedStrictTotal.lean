module

public import KiwiLean.SpeyerP2bcSupport.P2bBalancedColorSupport

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Matroid Polynomial Set
open scoped Classical BigOperators

theorem strict_balanced_dilworth_proper {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (hn : ∀ i,M.IsNonloop i) (hbal : n+2=2*M.eRank.toNat)
    (hstrict : ∀ X ⊂ M.E, X.Nonempty → (X.ncard : ℤ)<2*zRank M X)
    (S : Finset (Fin (n+2))) :
    (diagonalDilworth M (fun i _=>hn i)).Indep (S : Set (Fin (n+2))) ↔ S ≠ Finset.univ := by
  rw [diagonalDilworth_indep]
  constructor
  · intro h eq
    have H := h.2 M.E (by rw [eq,Finset.coe_univ,hg]) (hg ▸ univ_nonempty)
    have W : (M.E.ncard:ℤ)+1≤2*(M.eRank.toNat:ℤ) := by
      simpa only [zCard,Set.ncard,zRank,eRk_ground] using H
    rw [hg,Set.ncard_univ,Nat.card_fin] at W
    omega
  · intro h
    have H : (S : Set (Fin (n+2))) ⊂ M.E := by
      rw [hg]
      refine (subset_univ _).ssubset_of_ne ?_
      intro eq
      apply h
      exact Finset.coe_injective (eq.trans Finset.coe_univ.symm)
    refine ⟨H.subset,fun X hX he => ?_⟩
    have G := hstrict X (lt_of_le_of_lt hX H) he
    change zCard X < 2*zRank M X at G
    omega

theorem strict_balanced_transversal_euler_total {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (w₁ w₂ : Fin (n+2)→ℝ) (hn : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (hbal : n+2=2*M.eRank.toNat)
    (hstrict : ∀ X ⊂ M.E, X.Nonempty → (X.ncard : ℤ)<2*zRank M X) :
    (∑ T : Finset (Fin (n+2)), stableMixedEuler M w₁ w₂ ∅ (Finset.univ.image (transversalLabel T))) = -1 := by
  rw [tropical_transversal_euler_total M w₁ w₂ hn hgen]
  simp only [strict_balanced_dilworth_proper M hg hn hbal hstrict]
  have H := Finset.prod_add (fun _ : Fin (n+2) => (-1:ℚ)) (fun _ : Fin (n+2) => (1:ℚ)) Finset.univ
  simp only [neg_add_cancel,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    Finset.powerset_univ] at H
  norm_num at H
  have E : (-1:ℚ)^(n+2)=1 := by rw [hbal,pow_mul]; norm_num
  have W := Finset.add_sum_erase (Finset.univ : Finset (Finset (Fin (n+2)))) (fun S => (-1:ℚ)^S.card)
    (Finset.mem_univ Finset.univ)
  rw [←Finset.sum_filter]
  change ∑ S ∈ (Finset.univ : Finset (Finset (Fin (n+2)))).filter (· ≠ Finset.univ), (-1:ℚ)^S.card = -1
  have T : (Finset.univ : Finset (Finset (Fin (n+2)))).filter (· ≠ Finset.univ) =
      Finset.univ.erase Finset.univ := by ext S; simp
  rw [T]
  rw [Finset.card_univ,Fintype.card_fin,E,←H] at W
  linarith

#print axioms strict_balanced_transversal_euler_total
end KiwiLean.Speyer.Structure.Cells
