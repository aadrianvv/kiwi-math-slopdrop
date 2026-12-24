module

public import KiwiLean.SpeyerP2bcSupport.FreePrefix

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical
variable {n : ℕ}

noncomputable def prefixRankNat (M : Matroid (Fin n)) (s : FinOrder n) (k : ℕ) : ℕ :=
  (M.eRk (orderPrefixSet s k)).toNat

theorem prefixRankNat_le (M : Matroid (Fin n)) (s : FinOrder n) (k : ℕ) :
    prefixRankNat M s k ≤ M.eRank.toNat :=
  ENat.toNat_le_toNat (M.eRk_le_eRank _) (by rw [←eRk_ground]; exact finite_eRk _ _)

theorem free_prefixRankNat (M : Matroid (Fin n)) (hM : M.E=univ) (s : FinOrder n)
    (p : Fin (n+1)) (k : ℕ) :
    prefixRankNat (addFreePoint M) (insertFreeOrder s p) k =
      min M.eRank.toNat (prefixRankNat M s (k-(if p.val<k then 1 else 0)) +
        if p.val<k then 1 else 0) := by
  unfold prefixRankNat
  rw [addFreePoint_prefix_rank M hM]
  have H (a b : ℕ) : min (a:ℕ∞) (b:ℕ∞) = ((min a b : ℕ):ℕ∞) := by
    rcases le_total a b with h | h
    · rw [min_eq_left (ENat.natCast_le_natCast.mpr h),min_eq_left h]
    · rw [min_eq_right (ENat.natCast_le_natCast.mpr h),min_eq_right h]
  split
  · set r := M.eRk (orderPrefixSet s (k-1))
    have hr : r ≠ ⊤ := finite_eRk _ _
    conv_lhs => rw [← ENat.natCast_toNat hr,←ENat.natCast_one,←ENat.natCast_add,H,ENat.toNat_natCast]
  · simp only [add_zero,Nat.sub_zero]
    set r := M.eRk (orderPrefixSet s k)
    have hr : r ≠ ⊤ := finite_eRk _ _
    conv_lhs => rw [← ENat.natCast_toNat hr,H,ENat.toNat_natCast]

theorem flag_prefix_strict (M : Matroid (Fin n)) (s : FinOrder n) (i : Fin n) :
    orderBasisFlag M s i = true ↔ prefixRankNat M s i.val < prefixRankNat M s (i.val+1) := by
  change takes M (orderPrefixSet s i.val) (s i) = true ↔ _
  unfold takes
  rw [@decide_eq_true_eq _ (Classical.propDecidable _),←orderPrefix_succ s i]
  exact Int.ofNat_lt

theorem addFreePoint_flag_new (M : Matroid (Fin n)) (hM : M.E=univ) (s : FinOrder n)
    (p : Fin (n+1)) :
    orderBasisFlag (addFreePoint M) (insertFreeOrder s p) p = true ↔
      prefixRankNat M s p.val < M.eRank.toNat := by
  rw [flag_prefix_strict,free_prefixRankNat M hM,free_prefixRankNat M hM]
  simp only [lt_self_iff_false,ite_false,Nat.sub_zero,add_zero,Nat.lt_succ_self,ite_true,Nat.add_sub_cancel]
  have H := prefixRankNat_le M s p.val
  omega

theorem addFreePoint_flag_old (M : Matroid (Fin n)) (hM : M.E=univ) (s : FinOrder n)
    (p : Fin (n+1)) (i : Fin n) :
    orderBasisFlag (addFreePoint M) (insertFreeOrder s p) (p.succAbove i) = true ↔
      orderBasisFlag M s i = true ∧
        (i.val < p.val ∨ prefixRankNat M s (i.val+1) < M.eRank.toNat) := by
  rw [flag_prefix_strict,flag_prefix_strict,free_prefixRankNat M hM,free_prefixRankNat M hM]
  have H₀ := prefixRankNat_le M s i.val
  have H₁ := prefixRankNat_le M s (i.val+1)
  have jump : prefixRankNat M s (i.val+1) ≤ prefixRankNat M s i.val+1 := by
    have H := zRank_insert_le M (s i) (orderPrefixSet s i.val)
    rw [←orderPrefix_succ s i] at H
    change ((prefixRankNat M s (i.val+1) : ℕ) : ℤ) ≤ ((prefixRankNat M s i.val : ℕ) : ℤ) + 1 at H
    exact_mod_cast H
  by_cases h : i.castSucc < p
  · have H : i.val < p.val := h
    rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.val_castSucc]
    have K : ¬ p.val < i.val+1 := by omega
    have K' : ¬ p.val < i.val := by omega
    simp [H,K,K',min_eq_right H₀,min_eq_right H₁]
  · have H : p.val ≤ i.val := le_of_not_gt h
    rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),Fin.val_succ]
    have K : p.val < i.val+1 := by omega
    have K' : p.val < i.val+1+1 := by omega
    have h' : ¬ i.val < p.val := by omega
    simp only [K,K',ite_true,Nat.add_sub_cancel,h',false_or]
    omega

#print axioms addFreePoint_flag_old
#print axioms addFreePoint_flag_new
end KiwiLean.Speyer.Structure.Cells
