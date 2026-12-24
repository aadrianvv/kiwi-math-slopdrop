module

public import KiwiLean.SpeyerP2bcSupport.P2bChartTopSign
public import KiwiLean.SpeyerP2bcSupport.P2bChartTransversal
public import KiwiLean.SpeyerP2bcSupport.P2bChartCommonBox
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignTropicalTransversal

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped Classical BigOperators

theorem stable_transversal_nonpos_of_expected {n : ℕ} (M : Matroid (Fin (n+2)))
    (w₁ w₂ : Fin (n+2)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (hr : 0 < M.eRank.toNat)
    (hD : (diagonalDilworth M (fun i _=>hnl i)).eRank.toNat=2*M.eRank.toNat-1)
    (A : Finset (Bool×Fin (n+2))) (hA : A.card=n+2) :
    stableMixedEuler M w₁ w₂ ∅ A≤0 := by
  by_cases H : ∃ i, (true,i)∈A ∧ (false,i)∈A
  · obtain ⟨i,hi,hj⟩ := H
    exact (stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hnl i) ∅ A hi hj).le
  · have H0 : ∀ i, ¬ ((true,i)∈A ∧ (false,i)∈A) := fun i hi=>H ⟨i,hi⟩
    obtain ⟨T,eq⟩ : ∃ T : Finset (Fin (n+2)), A = Finset.univ.image (transversalLabel T) := by
      refine ⟨Finset.univ.filter (fun i=>(true,i)∈A),?_⟩
      refine (chart_full_transversal A hA H0).trans ?_
      congr 1
      funext i
      simp only [transversalLabel,Finset.mem_filter,Finset.mem_univ,true_and]
    rw [eq]
    have J := tropical_transversal_euler_sign M w₁ w₂ hnl hgen T
    rw [hD,show 2*M.eRank.toNat-1=2*(M.eRank.toNat-1)+1 by omega,
      pow_succ,pow_mul] at J
    norm_num at J
    linarith

theorem connected_exterior_sign_of_stable {n : ℕ} (M : Matroid (Fin (n+2))) (hg : M.E=univ)
    (T : Fin (n+2)→ℝˣ) (ht : Function.Injective T) (hT : ∀ i, 0<(T i : ℝ))
    (w₁ w₂ : Fin (n+2)→ℝ) (hgen : LinearIndependent ℚ (w₂-w₁))
    (hs : ∀ A : Finset (Bool×Fin (n+2)), A.card=n+2 →
      chartColorCount false A=M✶.eRank.toNat → stableMixedEuler M w₁ w₂ ∅ A≤0) :
    0 ≤ (-1:ℝ)^(M.eRank.toNat+M✶.eRank.toNat+1)*
      (((diagonalExteriorSum T ht M hg).coeff M✶.eRank.toNat).coeff M.eRank.toNat) := by
  obtain ⟨R,hFaces,hDemands⟩ := chart_common_box M w₁ w₂
  rw [chartPoly_eq_diagonalExterior M hg w₁ w₂ _ _ hgen hFaces T ht]
  apply chartTop_nonpos_of_stable M w₁ w₂ _ _ hDemands T hT
  intro A h₁ h₂
  exact hs A (by rw [←chartColorCount_total A,h₁,h₂,chart_rank_corank M hg]) h₂

#print axioms stable_transversal_nonpos_of_expected
end KiwiLean.Speyer.Structure.Cells
