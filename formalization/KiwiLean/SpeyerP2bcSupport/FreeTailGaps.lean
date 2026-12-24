module

public import KiwiLean.SpeyerP2bcSupport.FreeCorrectionForm

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Polynomial
open scoped BigOperators Classical Polynomial

theorem sum_tail_gaps {n : ℕ} (a : Fin (n+1) → ℝ) (b : Fin (n+1)) :
    a (Fin.last n)-a b =
      ∑ i : Fin n, if b.val ≤ i.val then a i.succ-a i.castSucc else 0 := by
  let f (i : ℕ) := if h : i<n+1 then a ⟨i,h⟩ else 0
  have E (i : Fin n) : f (i.val+1)-f i.val = a i.succ-a i.castSucc := by
    have H := i.isLt
    dsimp only [f]
    rw [dite_eq_left (by omega),dite_eq_left (by omega)]; try rfl
  have H : (∑ i ∈ Finset.range n, if b.val ≤ i then f (i+1)-f i else 0) = f n-f b.val := by
    have E₁ : (∑ i ∈ Finset.range n, if b.val ≤ i then f (i+1)-f i else 0) =
        ∑ i ∈ Finset.Ico b.val n, (f (i+1)-f i) := by
      rw [←Finset.sum_filter]
      apply Finset.sum_congr _ fun _ _ => rfl
      ext i
      simp only [Finset.mem_filter,Finset.mem_range,Finset.mem_Ico,and_comm]
    rw [E₁,Finset.sum_Ico_eq_sub _ (by have := b.isLt; omega),Finset.sum_range_sub,Finset.sum_range_sub]
    ring
  rw [← Fin.sum_univ_eq_sum_range] at H
  have h₀ : f n = a (Fin.last n) := by dsimp only [f]; rw [dite_eq_left (by omega)]; try rfl
  have hb : f b.val = a b := by dsimp only [f]; rw [dite_eq_left b.isLt]
  simpa only [E,h₀,hb] using H.symm

theorem prefix_spans_iff_after_pivot {n : ℕ} (M : Matroid (Fin (n+1))) (s : FinOrder (n+1))
    (b : Fin (n+1)) (H : ∀ k, prefixRankNat M s k < M.eRank.toNat ↔ k ≤ b.val)
    (i : Fin n) :
    M.eRk (orderPrefixSet s (i.val+1)) = M.eRank ↔ b.val ≤ i.val := by
  have hm := prefixRankNat_le M s (i.val+1)
  have he : prefixRankNat M s (i.val+1)=M.eRank.toNat ↔
      M.eRk (orderPrefixSet s (i.val+1)) = M.eRank := by
    constructor
    · intro h
      change (M.eRk (orderPrefixSet s (i.val+1))).toNat = M.eRank.toNat at h
      have hel := congrArg (fun m : ℕ => (m:ℕ∞)) h
      rw [ENat.natCast_toNat (finite_eRk _ _),ENat.natCast_toNat (by rw [←eRk_ground]; exact finite_eRk _ _)] at hel
      exact hel
    · intro h
      unfold prefixRankNat
      rw [h]
  rw [←he]
  have hh := H (i.val+1)
  omega

#print axioms sum_tail_gaps
end KiwiLean.Speyer.Structure.Cells
