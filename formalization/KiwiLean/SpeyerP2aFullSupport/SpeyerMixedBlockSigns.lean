module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedBlockDegrees

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial

noncomputable def localQWeight {n : ℕ} (M : Matroid (Fin (n+1))) (z : Fin (n+1) → ℝ) : ℝ :=
  ∑ p : FixedOrder (n+1), quotientProduct (orderBasisFlag M p) (z ∘ p) /
    adjacentDenom (List.ofFn (z ∘ p))

noncomputable def localBWeight {n : ℕ} (M : Matroid (Fin (n+1))) (z : Fin (n+1) → ℝ) : ℝ[X] :=
  ∑ p : FixedOrder (n+1), C ((adjacentDenom (List.ofFn (z ∘ p)))⁻¹) *
    basisFactor (orderBasisFlag M p) (z ∘ p)

theorem localQWeight_def {n : ℕ} (M : Matroid (Fin (n+1))) (z : Fin (n+1) → ℝ) :
    localQWeight M z = localQBy M id z := by
  simp only [localQWeight,localQBy,localLinear_at_zero,Function.id_comp]
  apply Finset.sum_congr rfl
  intro p _
  have H := funext (orderFlag_eq_rankJump M p)
  rw [H]

theorem localQWeight_support_sign {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    (localQWeight M z ≠ 0 → n ≤ n+1-M.eRank.toNat) ∧
    (n+1-M.eRank.toNat=n → 0 ≤ localQWeight M z) := by
  cases n with
  | zero =>
    refine ⟨fun _ => Nat.zero_le _,?_⟩
    intro hn
    have H := orderFlag_sum_rank M hM (Equiv.refl _)
    have S : orderBasisFlag M (Equiv.refl _) 0=true := by
      by_contra C
      have K : M.eRank.toNat=0 := by
        rw [←H,Fin.sum_univ_one,ite_eq_right C]
      omega
    unfold localQWeight
    rw [Finset.sum_eq_single_of_mem (Equiv.refl _) (Finset.mem_univ _)]
    · simp [quotientProduct,S,adjacentDenom,List.ofFn_succ]
    · intro s _ h
      apply (h ?_).elim
      apply Equiv.ext
      intro i
      apply Fin.ext
      have H := (s i).isLt
      have K := i.isLt
      change (s i).val = i.val
      omega
  | succ n =>
    rw [localQWeight_def,localQBy_full M id Function.injective_id (by simp [hM]) z hz]
    split
    · next H =>
      have E : M.eRank.toNat=1 := by rw [H.1]; rfl
      rw [E]
      exact ⟨fun _ => by omega,fun _ => zero_le_one⟩
    · exact ⟨fun h => (h rfl).elim,fun _ => le_rfl⟩

theorem localBWeight_trailing {n : ℕ} (M : Matroid (Fin (n+1))) (hM : M.E=univ)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) :
    ∃ r : ℝ[X], 0 ≤ r.coeff 0 ∧ localBWeight M z = X^n*r := by
  cases n with
  | zero =>
    refine ⟨localBWeight M z,?_ ,by simp⟩
    unfold localBWeight
    rw [finsetSum_coeff]
    apply Finset.sum_nonneg
    intro s _
    rw [coeff_C_mul,basisFactor_at_zero,mul_one]
    simp [adjacentDenom,List.ofFn_succ]
  | succ n =>
    change ∃ r : ℝ[X], 0 ≤ r.coeff 0 ∧ localBPolyBy M z = X^(n+1)*r
    rw [localBPolyBy_monomial M hM z hz]
    split
    · next H =>
      have K := zRank_dual_add M (X:=M.E) Subset.rfl
      have A : zRank M✶ M.E = (M✶.eRank.toNat : ℤ) := by
        unfold zRank
        rw [←dual_ground (M:=M),eRk_ground]
      have B : zRank M M.E = (M.eRank.toNat : ℤ) := by unfold zRank; rw [eRk_ground]
      have N : zCard M.E=(n:ℤ)+2 := by
        unfold zCard
        rw [hM,encard_univ, ENat.card_eq_coe_fintype_card,Fintype.card_fin]
        simp only [ENat.toNat_natCast,Int.natCast_add]
        ring
      rw [A,B,N,Set.sdiff_self,H.1] at K
      have E : M.eRank.toNat=n+1 := by simp [zRank] at K; omega
      exact ⟨1,by simp,by simp [E]⟩
    · exact ⟨0,by simp,by simp⟩

#print axioms localBWeight_trailing
end KiwiLean.Speyer.Structure.Cells
