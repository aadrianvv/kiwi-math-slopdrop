module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedReflect
public import KiwiLean.SpeyerP2aFullSupport.SpeyerSeriesBasis

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical
variable {n : ℕ}

def revOrder (s : FinOrder (n+1)) : FinOrder (n+1) := Fin.revPerm.trans s

theorem revOrder_atPos (s : FinOrder (n+1)) (i : Fin (n+1)) :
    atPos (revOrder s) i = n-atPos s i := by
  simp [atPos,revOrder,Fin.val_rev]

theorem revOrder_prefix_complement (s : FinOrder (n+1)) (k : ℕ) (hk : k≤n+1) :
    univ \ orderPrefixSet (revOrder s) k = orderPrefixSet s (n+1-k) := by
  ext i
  simp only [mem_sdiff,mem_univ,true_and]
  change ¬atPos (revOrder s) i < k ↔ atPos s i < n+1-k
  rw [revOrder_atPos]
  have hi := (s.symm i).isLt
  change atPos s i < n+1 at hi
  omega

theorem dual_orderFlag (M : Matroid (Fin (n+1))) (hM : M.E=univ) (s : FinOrder (n+1)) (i : Fin (n+1)) :
    orderBasisFlag M✶ (revOrder s) i.rev = !(orderBasisFlag M s i) := by
  let j := i.rev
  let A := orderPrefixSet (revOrder s) j.val
  let B := orderPrefixSet (revOrder s) (j.val+1)
  have hc : B=insert (s i) A := by
    change orderPrefixSet (revOrder s) (j.val+1) = _
    rw [orderPrefix_succ]
    have J : revOrder s j=s i := by simp [revOrder,j,Fin.rev_rev]
    rw [J]
  have H : s i∉A := by
    change ¬atPos (revOrder s) (s i) < j.val
    rw [revOrder_atPos]
    simp [atPos,j,Fin.val_rev]
  have hb : zCard B = zCard A+1 := hc ▸ zCard_insert H
  have E₁ : M.E \ A = orderPrefixSet s (i.val+1) := by
    rw [hM,revOrder_prefix_complement _ _ j.isLt.le]
    congr 1
    have := i.isLt
    simp [j,Fin.val_rev]
    omega
  have E₂ : M.E \ B = orderPrefixSet s i.val := by
    rw [hM,revOrder_prefix_complement _ _ j.isLt]
    congr 1
    have := i.isLt
    simp [j,Fin.val_rev]
    omega
  have Z₁ := zRank_dual_add M (X:=A) (by rw [hM]; exact subset_univ _)
  have Z₂ := zRank_dual_add M (X:=B) (by rw [hM]; exact subset_univ _)
  rw [E₁] at Z₁
  rw [E₂,hb] at Z₂
  have S := takes_rank_increment M (orderPrefixSet s i.val) (s i)
  rw [←orderPrefix_succ] at S
  have T := takes_rank_increment M✶ A (s i)
  rw [←hc] at T
  have J : revOrder s j=s i := by simp [revOrder,j,Fin.rev_rev]
  change takes M✶ A (revOrder s j) = !(takes M (orderPrefixSet s i.val) (s i))
  rw [J]
  generalize hs : takes M (orderPrefixSet s i.val) (s i) = u at S ⊢
  generalize ht : takes M✶ A (s i) = v at T ⊢
  cases u <;> cases v <;> simp at S T ⊢ <;> omega

#print axioms dual_orderFlag
end KiwiLean.Speyer.Structure.Cells
