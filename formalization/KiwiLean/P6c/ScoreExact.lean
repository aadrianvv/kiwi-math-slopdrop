import KiwiLean.P6c.GlobalInteger
import KiwiLean.P6c.LocalBalance

noncomputable section
namespace KiwiLean.P6c.Global
open Finset

variable {r n N : ℕ}

private theorem first_prefix (M : List (Fin r)) (f : Fin (n+1) → Fin r) :
    M.toFinset ∪ (Iic (0 : Fin (n+1))).image f = (f 0 :: M).toFinset := by
  have H : Iic (0 : Fin (n+1)) = {0} := by
    ext i
    rw [mem_Iic, mem_singleton]
    exact ⟨fun h ↦ le_antisymm h (Fin.zero_le i), fun h ↦ h.le⟩
  ext i
  simp [H, or_comm]

private theorem next_prefix (M : List (Fin r)) (f : Fin (n+1) → Fin r) (t : Fin n) :
    M.toFinset ∪ (Iic t.succ).image f =
      (f 0 :: M).toFinset ∪ (Iic t).image (fun i ↦ f i.succ) := by
  ext i
  simp only [mem_union, mem_image, mem_Iic, List.toFinset_cons, mem_insert]
  have H : (∃ j ≤ t.succ, f j = i) ↔ i = f 0 ∨ ∃ j ≤ t, f j.succ = i := by
    rw [Fin.exists_fin_succ]
    simp [eq_comm]
  rw [H]
  tauto

/-- Prefix sizes in Local.W are the length plus the supremum so far. -/
theorem sizes_as_product (d : Fin r → ℕ) (f : Fin n → Fin r) (M : List (Fin r)) :
    (Local.sizes d M (List.ofFn f)).prod =
      ∏ t : Fin n, (M.length + t.val + 1 + (M.toFinset ∪ (Iic t).image f).sup d) := by
  induction n generalizing M with
  | zero => simp [Local.sizes]
  | succ n ih =>
    rw [List.ofFn_succ, Local.sizes, List.prod_cons, Fin.prod_univ_succ, first_prefix]
    rw [ih]
    simp only [List.length_cons, Fin.val_zero, add_zero, Fin.val_succ, next_prefix]
    congr 1
    apply Finset.prod_congr rfl
    intro t _
    rw [show M.length + 1 + t.val + 1 = M.length + (t.val + 1) + 1 by omega]

theorem sizes_pick {d : Fin r → ℕ} (hd : Antitone d) (σ : Equiv.Perm (Fin r)) :
    (Local.sizes d [] (List.ofFn σ)).prod =
      ∏ t : Fin r, (t.val+1+d (pick σ t)) := by
  rw [sizes_as_product]
  simp only [List.length_nil, zero_add, List.toFinset_nil, empty_union]
  apply Finset.prod_congr rfl
  intro t _
  congr 1
  apply le_antisymm
  · apply Finset.sup_le
    intro a ha
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    exact hd (pick_le σ t i (mem_Iic.mp hi))
  · apply Finset.le_sup (f := d)
    obtain ⟨i,hi,he⟩ := pick_mem σ t
    exact mem_image.mpr ⟨i,mem_Iic.mpr hi,he⟩

private theorem W_reindex (d : Fin r → ℕ) (hn : Fintype.card (Fin r) = n) :
    Local.W d = ∑ σ : Fin n ≃ Fin r, ((Local.sizes d [] (List.ofFn σ)).prod : ℝ)⁻¹ := by
  subst n
  rfl

theorem score_eq_W (_hN : 0 < N) {d : Fin r → ℕ} (hd : Antitone d) :
    score pick N (deficit N d) = ((N:ℝ)^r * Local.W d) / (r.factorial : ℝ) := by
  rw [score, W_reindex d (Fintype.card_fin r), Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro σ _
  rw [sizes_pick hd σ, Nat.cast_prod, ← Finset.prod_inv_distrib]
  have hconst : (N:ℝ)^r = ∏ _i : Fin r, (N:ℝ) := by simp
  rw [hconst, ← Finset.prod_mul_distrib]
  apply Finset.prod_congr rfl
  intro t _
  unfold deficit
  push_cast
  rw [show 1 + ((t.val : ℝ) + 1) / N - (1 - (d (pick σ t):ℝ) / N) =
      ((t.val:ℝ) + 1 + d (pick σ t)) / N by ring]
  rw [inv_div, div_eq_mul_inv]

#print axioms sizes_pick
#print axioms score_eq_W
end KiwiLean.P6c.Global
end
