import KiwiLean.Wave51_2ForestSupport.Moments

namespace KiwiLean.Wave51_2

theorem leafTrees_lt {h : List ℤ} {m : ℕ} (hmn : m < h.length) (w : BlockClass m h) :
    (leafTrees w).card < m := by
  classical
  have Hsub : leafTrees w ⊆ Finset.univ := Finset.subset_univ _
  have Hle := Finset.card_le_card Hsub
  rw [Finset.card_univ,Fintype.card_fin] at Hle
  by_contra! h
  have Hall : leafTrees w = Finset.univ := Finset.eq_of_subset_of_card_le Hsub (by
    rw [Finset.card_univ,Fintype.card_fin]; exact h)
  have he (v : List ℤ) (hv : v ∈ w.val) : v = [-1] := by
    obtain ⟨i,hi,he⟩ := List.getElem_of_mem hv
    let j : Fin m := ⟨i, hi.trans_eq w.property.1⟩
    have H : j ∈ leafTrees w := by simp [Hall]
    exact he.symm.trans (Finset.mem_filter.mp H).2
  have hrep := List.eq_replicate_of_mem he
  have hh : w.val.flatten.length = w.val.length := by
    conv_lhs => rw [hrep]
    simp
  rw [w.property.1] at hh
  have H := w.property.2.2.length_eq
  omega

theorem histogram_leaves_lt (h : List ℤ) (m : ℕ) (hm : m < h.length)
    (hs : h.sum = -(m : ℤ)) : h.count (-1) ≤ h.length-1 := by
  have hl := List.count_le_length (a := (-1 : ℤ)) (l := h)
  by_contra! hg
  have he : h.count (-1) = h.length := by omega
  have hr := List.replicate_count_eq_of_count_eq_length he
  have H := congrArg List.sum hr
  simp only [List.sum_replicate,nsmul_eq_mul,hs,he] at H
  omega

noncomputable def forestPmf (h : List ℤ) (m j : ℕ) : ℚ := by
  classical
  exact qcard {w : BlockClass m h // (leafTrees w).card = j} / qcard (BlockClass m h)

def hypergeomPmf (N L d j : ℕ) : ℚ :=
  (L.choose j : ℚ) * ((N-L).choose (d-j) : ℚ) / (N.choose d : ℚ)

theorem forest_pmf_moment (h : List ℤ) (m k : ℕ) (hmn : m < h.length) :
    (∑ j ∈ Finset.range m, (j.choose k : ℚ) * forestPmf h m j) =
      (∑ w : BlockClass m h, ((leafTrees w).card.choose k : ℚ)) /
      qcard (BlockClass m h) := by
  classical
  unfold forestPmf
  simp_rw [← mul_div_assoc, ← Finset.sum_div, qcard_subtype_sum, Finset.mul_sum]
  congr 1
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  rw [Finset.sum_eq_single (leafTrees w).card]
  · simp
  · intro j _ hj
    simp [Ne.symm hj]
  · intro h
    exact (h (Finset.mem_range.mpr (leafTrees_lt hmn w))).elim

theorem hypergeom_moment (N L d k : ℕ) (hL : L ≤ N) (hd : d ≤ N) (hk : k ≤ d) :
    (∑ j ∈ Finset.range (d+1), (j.choose k : ℚ) * hypergeomPmf N L d j) =
    (d.choose k : ℚ) * (L.choose k : ℚ) / (N.choose k : ℚ) := by
  have H : (∑ j ∈ Finset.range (d+1),
      (j.choose k : ℚ) * (L.choose j : ℚ) * ((N-L).choose (d-j) : ℚ)) *
        (N.choose k : ℚ) = (d.choose k : ℚ) * (L.choose k : ℚ) * (N.choose d : ℚ) := by
    exact_mod_cast hypergeom_moment_nat N L d k hL hd hk
  unfold hypergeomPmf
  simp_rw [← mul_div_assoc, ← mul_assoc, ← Finset.sum_div]
  have h1 : (N.choose k : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos (hk.trans hd))
  have h2 : (N.choose d : ℚ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt (Nat.choose_pos hd)
  field_simp
  linear_combination H

theorem exact_hypergeometric_singleton_law (h : List ℤ) (m : ℕ)
    (hmn : m < h.length) (hm : 0 < m) (hs : h.sum = -(m : ℤ))
    (ha : ∀ a ∈ h, -1 ≤ a) (j : ℕ) (hj : j < m) :
    forestPmf h m j = hypergeomPmf (h.length-1) (h.count (-1)) (m-1) j := by
  have HH := histogram_leaves_lt h m hmn hs
  have hM : m-1+1 = m := by omega
  apply binomial_moments_injective (m-1) _ j (by omega)
  intro k hk
  rw [hM, forest_pmf_moment _ _ _ hmn, forest_binomial_moment _ _ _ (by omega) hs ha (by omega)]
  have he := hypergeom_moment (h.length-1) (h.count (-1)) (m-1) k HH (by omega) hk
  rw [hM] at he
  exact he.symm

/-- At fixed histogram, the probability of exactly one nonsingleton component. -/
theorem one_nonsingleton_probability (h : List ℤ) (m : ℕ)
    (hmn : m < h.length) (hm : 0 < m) (hs : h.sum = -(m : ℤ))
    (ha : ∀ a ∈ h, -1 ≤ a) :
    forestPmf h m (m-1) =
      ((h.count (-1)).choose (m-1) : ℚ) / ((h.length-1).choose (m-1) : ℚ) := by
  rw [exact_hypergeometric_singleton_law h m hmn hm hs ha (m-1) (by omega)]
  simp [hypergeomPmf]

theorem list_cast_get {α : Type} (l : List α) {n : ℕ} (hn : l.length = n) :
    List.ofFn (fun j : Fin n => l.get (Fin.cast hn.symm j)) = l := by
  subst n
  exact List.ofFn_get l

/-- Outside the all-singleton case, the unique remaining length must be n−m+1. -/
theorem unique_nonsingleton_length {h : List ℤ} {m : ℕ} (hmn : m < h.length)
    (w : BlockClass m h) (he : (leafTrees w).card = m-1) :
    ∃! i : Fin m, treeAt w i ≠ [-1] ∧ (treeAt w i).length = h.length - m + 1 := by
  classical
  have hm : 0 < m := by
    by_contra! h
    have hw := w.property.1
    have hz : w.val = [] := List.length_eq_zero_iff.mp (by omega : w.val.length = 0)
    have H := w.property.2.2.length_eq
    simp [hz] at H
    omega
  let S := (leafTrees w)ᶜ
  have Hcard : S.card = 1 := by
    rw [show S = (leafTrees w)ᶜ by rfl,Finset.card_compl,Fintype.card_fin,he]
    omega
  obtain ⟨i,hi⟩ := Finset.card_eq_one.mp Hcard
  have HI : treeAt w i ≠ [-1] := by
    have Hmem : i ∈ S := by simp [hi]
    simpa [S,leafTrees] using Hmem
  have Hother (j : Fin m) (hj : j ≠ i) : treeAt w j = [-1] := by
    have Hmem : j ∉ S := by simp [hi,hj]
    simpa [S,leafTrees] using Hmem
  have Hsum : (∑ j : Fin m, (treeAt w j).length) = h.length := by
    have Hword : List.ofFn (treeAt w) = w.val := by
      exact list_cast_get w.val w.property.1
    rw [← List.sum_ofFn]
    change (List.ofFn (List.length ∘ treeAt w)).sum = _
    rw [← List.map_ofFn, Hword, ← List.length_flatten]
    exact w.property.2.2.length_eq
  have Hformula : (∑ j : Fin m, (treeAt w j).length) = m-1 + (treeAt w i).length := by
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ i)]
    have H : (∑ j ∈ (Finset.univ : Finset (Fin m)).erase i, (treeAt w j).length) = m-1 := by
      have hh : ∀ j ∈ (Finset.univ : Finset (Fin m)).erase i, (treeAt w j).length = 1 := by
        intro j hj
        simp [Hother j (Finset.ne_of_mem_erase hj)]
      rw [Finset.sum_congr rfl hh]
      simp
    rw [H]
  refine ⟨i,⟨HI,by omega⟩,?_⟩
  intro j hj
  by_contra H
  exact hj.1 (Hother j H)

end KiwiLean.Wave51_2
