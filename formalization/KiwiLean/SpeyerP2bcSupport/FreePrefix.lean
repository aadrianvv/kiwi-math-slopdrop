module

public import KiwiLean.SpeyerP2bcSupport.FreeOrder
public import KiwiLean.SpeyerP2bcSupport.FreeConnected

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set
open scoped Classical
variable {n : ℕ}

theorem insertFreeOrder_atPos_old (s : FinOrder n) (p : Fin (n+1)) (e : Fin n) :
    atPos (insertFreeOrder s p) e.castSucc = (p.succAbove (s.symm e)).val := by
  have H : (insertFreeOrder s p).symm e.castSucc = p.succAbove (s.symm e) :=
    (insertFreeOrder s p).symm_apply_eq.mpr (by rw [insertFreeOrder_skip,s.apply_symm_apply])
  exact congrArg Fin.val H

theorem insertFreeOrder_atPos_new (s : FinOrder n) (p : Fin (n+1)) :
    atPos (insertFreeOrder s p) (Fin.last n) = p.val := by
  have H : (insertFreeOrder s p).symm (Fin.last n) = p :=
    (insertFreeOrder s p).symm_apply_eq.mpr (insertFreeOrder_at s p).symm
  exact congrArg Fin.val H

theorem insertFreeOrder_prefix_preimage (s : FinOrder n) (p : Fin (n+1)) (k : ℕ) :
    Fin.castSucc ⁻¹' orderPrefixSet (insertFreeOrder s p) k =
      orderPrefixSet s (k - if p.val<k then 1 else 0) := by
  ext e
  change atPos (insertFreeOrder s p) e.castSucc < k ↔ atPos s e < _
  rw [insertFreeOrder_atPos_old]
  change (p.succAbove (s.symm e)).val < k ↔ (s.symm e).val < _
  by_cases h : (s.symm e).castSucc < p
  · rw [Fin.succAbove_of_castSucc_lt _ _ h,Fin.val_castSucc]
    have H : (s.symm e).val < p.val := h
    split <;> omega
  · rw [Fin.succAbove_of_le_castSucc _ _ (le_of_not_gt h),Fin.val_succ]
    have H : p.val ≤ (s.symm e).val := le_of_not_gt h
    split <;> omega

theorem addFreePoint_prefix_rank (M : Matroid (Fin n)) (hM : M.E=univ)
    (s : FinOrder n) (p : Fin (n+1)) (k : ℕ) :
    (addFreePoint M).eRk (orderPrefixSet (insertFreeOrder s p) k) =
      min (M.eRank.toNat : ℕ∞)
        (M.eRk (orderPrefixSet s (k - if p.val<k then 1 else 0)) +
          if p.val<k then 1 else 0) := by
  rw [addFreePoint_eRk M hM,insertFreeOrder_prefix_preimage]
  have H : Fin.last n ∈ orderPrefixSet (insertFreeOrder s p) k ↔ p.val<k := by
    change atPos (insertFreeOrder s p) (Fin.last n) < k ↔ _
    rw [insertFreeOrder_atPos_new]
  simp only [H]

#print axioms addFreePoint_prefix_rank
end KiwiLean.Speyer.Structure.Cells
