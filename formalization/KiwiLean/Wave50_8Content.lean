module

public import KiwiLean.Wave50_8Necklace
import Mathlib.Data.List.FinRange
import Mathlib.Data.Finset.Prod

/-! Content of repeated words at scaled descent cuts. -/

@[expose] public section

namespace KiwiLean.Wave50_8Necklace

open Finset

/-- A word of length d*m formed by repeating its length-m block d times. -/
def repeatWord {m : ℕ} {β : Type*} (d : ℕ) (w : Fin m → β) : Fin (d * m) → β :=
  fun i => w i.modNat

private theorem countP_ofFn {n : ℕ} {β : Type*} (w : Fin n → β) (p : β → Bool) :
    (List.ofFn w).countP p = (univ.filter (fun i => p (w i) = true)).card := by
  rw [List.ofFn_eq_map, List.countP_map, List.countP_eq_length_filter]
  have hu : (List.finRange n).toFinset = univ := by simp
  rw [← List.toFinset_card_of_nodup ((List.nodup_finRange n).filter _),
    List.toFinset_filter, hu]
  rfl

private theorem countP_repeatWord {d m : ℕ} {β : Type*} (w : Fin m → β) (p : β → Bool) :
    (List.ofFn (repeatWord d w)).countP p = d * (List.ofFn w).countP p := by
  rw [countP_ofFn, countP_ofFn]
  conv_rhs => rw [← card_fin d, ← card_product]
  apply card_equiv (finProdFinEquiv.symm : Fin (d*m) ≃ Fin d × Fin m)
  intro i
  change i ∈ univ.filter (fun j => p (w j.modNat) = true) ↔
    (i.divNat, i.modNat) ∈ univ ×ˢ univ.filter (fun j => p (w j) = true)
  simp only [mem_filter, mem_univ, mem_product, true_and]

private theorem cutColor_lt_at {n : ℕ} (cuts : Finset ℕ) {j : Fin n}
    (hj : j.val ∈ cuts) (i : Fin n) : cutColor cuts i < cutColor cuts j ↔ i < j := by
  refine ⟨fun h => lt_of_not_ge (fun hji => h.not_ge (cutColor_monotone cuts hji)), ?_⟩
  intro h
  apply card_lt_card
  have hs : cuts.filter (· ≤ i.val) ⊆ cuts.filter (· ≤ j.val) := by
    simp only [Fin.lt_def] at h
    intro k hk
    obtain ⟨hk, hki⟩ := mem_filter.mp hk
    exact mem_filter.mpr ⟨hk, hki.trans h.le⟩
  exact (ssubset_iff_of_subset hs).mpr
    ⟨j.val, by simp [hj], by simp [hj, not_le.mpr h]⟩

private theorem cut_prefix_count {n : ℕ} (cuts : Finset ℕ) {j : Fin n}
    (hj : j.val ∈ cuts) :
    (List.ofFn (cutColor (n := n) cuts)).countP (fun x => decide (x < cutColor cuts j)) = j.val := by
  rw [countP_ofFn, ← card_range j.val]
  apply card_bij (fun i _ => i.val)
  · intro i hi
    simp only [mem_filter, mem_univ, true_and, decide_eq_true_eq,
      cutColor_lt_at cuts hj, Fin.lt_def] at hi
    exact mem_range.mpr hi
  · intro i _ k _ e
    exact Fin.ext e
  · intro i hi
    have h := mem_range.mp hi
    refine ⟨⟨i,h.trans j.isLt⟩, ?_, rfl⟩
    simpa only [mem_filter, mem_univ, true_and, decide_eq_true_eq,
      cutColor_lt_at cuts hj, Fin.lt_def] using h

private theorem cutColor_scale {d n m : ℕ} (hd : 0 < d) (cuts : Finset ℕ)
    (hall : ∀ j ∈ cuts, d ∣ j) (i : Fin n) (q : Fin m) (hq : q.val = i.val / d) :
    cutColor (cuts.image (· / d)) q = cutColor cuts i := by
  unfold cutColor
  rw [filter_image]
  have hf : cuts.filter (fun j => j / d ≤ q.val) = cuts.filter (· ≤ i.val) := by
    apply filter_congr
    intro j hj
    rw [hq, Nat.le_div_iff_mul_le hd, Nat.div_mul_cancel (hall j hj)]
  rw [hf]
  apply card_image_of_injOn
  intro x hx y hy hxy
  change x / d = y / d at hxy
  rw [← Nat.div_mul_cancel (hall x (mem_filter.mp hx).1),
    ← Nat.div_mul_cancel (hall y (mem_filter.mp hy).1), hxy]

private theorem scaled_reference_perm {d m : ℕ} (hd : 0 < d) (cuts : Finset ℕ)
    (hall : ∀ j ∈ cuts, d ∣ j) :
    (List.ofFn (cutColor (n := d*m) cuts)).Perm
      (List.ofFn (repeatWord d (cutColor (n := m) (cuts.image (· / d))))) := by
  let first : Fin (d*m) ≃ Fin (m*d) := finCongr (Nat.mul_comm d m)
  let flip : Fin (d*m) ≃ Fin (d*m) :=
    first.trans (finProdFinEquiv.symm.trans ((Equiv.prodComm _ _).trans finProdFinEquiv))
  have hmod (i : Fin (d*m)) : (flip i).modNat = (first i).divNat := by
    change (finProdFinEquiv ((first i).modNat, (first i).divNat)).modNat = (first i).divNat
    simpa only [finProdFinEquiv_symm_apply] using
      congrArg Prod.snd (finProdFinEquiv.symm_apply_apply ((first i).modNat, (first i).divNat))
  have he : cutColor (n := d*m) cuts =
      repeatWord d (cutColor (n := m) (cuts.image (· / d))) ∘ flip := by
    funext i
    change cutColor cuts i = cutColor (cuts.image (· / d)) (flip i).modNat
    rw [hmod]
    exact (cutColor_scale hd cuts hall i _ rfl).symm
  rw [he]
  exact Equiv.Perm.ofFn_comp_perm flip _

private theorem repeatWord_perm_iff {d m : ℕ} {w v : Fin m → ℕ} (hd : 0 < d) :
    (List.ofFn (repeatWord d w)).Perm (List.ofFn (repeatWord d v)) ↔
      (List.ofFn w).Perm (List.ofFn v) := by
  simp only [List.perm_iff_count, List.count_eq_countP, countP_repeatWord]
  exact ⟨fun h k => Nat.mul_left_cancel hd (h k),
    fun h k => congrArg (d * ·) (h k)⟩

/-- A repetition meets a cut content exactly when the cuts divide by the
repetition count and the repeated block has the resulting smaller content. -/
theorem repeatWord_cut_content_iff {d m : ℕ} (hd : 0 < d) (cuts : Finset ℕ)
    (hvalid : ∀ j ∈ cuts, j < d*m) (w : Fin m → ℕ) :
    (List.ofFn (repeatWord d w)).Perm (List.ofFn (cutColor (n := d*m) cuts)) ↔
      (∀ j ∈ cuts, d ∣ j) ∧
      (List.ofFn w).Perm (List.ofFn (cutColor (n := m) (cuts.image (· / d)))) := by
  refine ⟨fun h => ?_, ?_⟩
  · have hall : ∀ j ∈ cuts, d ∣ j := by
      intro j hj
      let i : Fin (d*m) := ⟨j, hvalid j hj⟩
      have e := h.countP_eq (fun x => decide (x < cutColor cuts i))
      rw [countP_repeatWord, cut_prefix_count cuts hj] at e
      exact ⟨_, e.symm⟩
    exact ⟨hall, (repeatWord_perm_iff hd).mp (h.trans (scaled_reference_perm hd cuts hall))⟩
  · rintro ⟨hall, hw⟩
    exact ((repeatWord_perm_iff hd).mpr hw).trans (scaled_reference_perm hd cuts hall).symm

#print axioms repeatWord_cut_content_iff

end KiwiLean.Wave50_8Necklace
