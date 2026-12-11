module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerOrderQuadratic

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Polynomial
open scoped BigOperators Polynomial Classical

theorem orderA_card {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (s : FinOrder (n+2)) : (orderA M s).card = M.eRank.toNat := by
  have H : ((orderA M s).map s.toEmbedding : Set (Fin (n+2))) = greedyPrefixSet M s (n+2) := by
    ext x
    obtain ⟨k,rfl⟩ := s.surjective x
    rw [greedyFlag_mem]
    simp [orderA]
  have C := congrArg Set.encard H
  rw [Set.encard_coe_eq_coe_finsetCard, Finset.card_map, (greedyFullBase M s hM).encard_eq_eRank] at C
  have K := congrArg ENat.toNat C
  simpa using K

theorem classicalHPoly_coeff_two {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (hr : 2≤M.eRank.toNat)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) :
    (classicalHPoly M (fun i => (T i : ℝ))).coeff 2 =
      -(∑ s, orderQuadWeight M a s * ∑ k∈orderW M s, a (s k)) := by
  apply extract_pole_coefficient (fun (s : FinOrder (n+2)) k => a (s k)) (orderW M)
    (orderQuadWeight M a) _ _ (valid_character_infinite a)
  intro h hh
  change h ≠ 0 ∧ ∀ i, 1-h*a i ≠ 0 at hh
  let U (i : Fin (n+2)) : ℝˣ := Units.mk0 _ (hh.2 i)
  have hU : Function.Injective U := by
    intro i j H
    apply ha
    have H' := congrArg (fun (u : ℝˣ) => (u : ℝ)) H
    change 1-h*a i = 1-h*a j at H'
    exact (mul_left_cancel₀ hh.1) (by linarith)
  rw [classicalHPoly_independent M hM hN hC T U hT hU]
  change h * (classicalHPoly M (fun i => 1-h*a i)).coeff 2 = _
  rw [classicalHPoly,finsetSum_coeff,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  apply orderQuad_scaled M a ha h hh.1 s
  rwa [orderA_card M hM s]

#print axioms classicalHPoly_coeff_two
end KiwiLean.Speyer.Structure
