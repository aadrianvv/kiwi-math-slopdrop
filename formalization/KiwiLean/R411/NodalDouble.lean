import KiwiLean.R411.NodalAlternation

/-! # A double zero costs two alternating samples

Insert a double zero twice in the sorted sample sequence. The mean value
theorem gives strictly alternating derivative values except at the repeated
point, where the derivative itself vanishes. A second step restores strict
alternation everywhere.
-/
noncomputable section
namespace KiwiLean.R411.Alternation
open Set

variable {f : ℝ → ℝ} {m j : ℕ} {u : ℕ → ℝ} {s x : ℝ}

theorem insertion_index (ho : ∀ i, i+1 < m → u i < u (i+1))
    (hne : ∀ i < m, u i ≠ x) :
    ∃ j ≤ m, (∀ i < j, u i < x) ∧ (∀ i, j ≤ i → i < m → x < u i) := by
  classical
  have he : ∃ i, m ≤ i ∨ x < u i := ⟨m,Or.inl le_rfl⟩
  let j := Nat.find he
  have hj : j ≤ m := Nat.find_min' he (Or.inl le_rfl)
  refine ⟨j,hj,?_,?_⟩
  · intro i hi
    exact lt_of_le_of_ne (le_of_not_gt (fun h => Nat.find_min he hi (Or.inr h)))
      (hne _ (by omega))
  intro i hi
  induction i, hi using Nat.le_induction with
  | base => exact fun hm => (Nat.find_spec he).resolve_left hm.not_ge
  | succ i _ ih => exact fun hm => (ih (by omega)).trans (ho i hm)

theorem Samples.insert (h : Samples f m) (hx : x ∈ Icc (-1:ℝ) 1) (hz : f x = 0) :
    ∃ (s : ℝ) (v : ℕ → ℝ) (j : ℕ), v j = x ∧ v (j+1) = x ∧
      (∀ i < m+2, v i ∈ Icc (-1:ℝ) 1) ∧ (∀ i < m+1, i ≠ j → v i < v (i+1)) ∧
      (∀ i < m+1, i ≠ j → 0 < s * (-1)^i * f (v i) + s * (-1)^(i+1) * f (v (i+1))) := by
  obtain ⟨s,u,hm,ho,hs⟩ := h
  have hne (i : ℕ) (hi : i < m) : u i ≠ x := by
    intro he
    have hh := hs i hi
    simp [he,hz] at hh
  obtain ⟨j,hj,hl,hr⟩ := insertion_index ho hne
  let v (i : ℕ) := if i < j then u i else if i < j+2 then x else u (i-2)
  have he : v j = x := by simp [v]
  have he' : v (j+1) = x := by simp [v]
  have hv (i : ℕ) (hi : i < m+2) (hi' : i ≠ j) (hi'' : i ≠ j+1) :
      0 < s * (-1)^i * f (v i) := by
    by_cases h : i < j
    · simp only [v,h,ite_true]
      exact hs i (by omega)
    simp only [v,h,ite_false,show ¬i < j+2 by omega]
    have hh : (-1:ℝ)^i = (-1:ℝ)^(i-2) := by
      conv => lhs; rw [show i = i-2+2 by omega,pow_add]
      norm_num
    rw [hh]
    exact hs _ (by omega)
  refine ⟨s,v,j,he,he',?_,?_,?_⟩
  · intro i hi
    unfold v
    split_ifs
    · exact hm i (by omega)
    · exact hx
    · exact hm _ (by omega)
  · intro i hi hne'
    rcases lt_or_gt_of_ne hne' with h|h
    · rw [show v i = u i from ite_eq_left h]
      by_cases h' : i+1 < j
      · rw [show v (i+1) = u (i+1) from ite_eq_left h']
        exact ho i (by omega)
      · rw [show i+1 = j by omega,he]
        exact hl i h
    · rw [show v (i+1) = u (i+1-2) by
        simp [v,show ¬i+1 < j by omega,show ¬i+1 < j+2 by omega]]
      by_cases h' : i = j+1
      · rw [h',he']
        exact hr _ (by omega) (by omega)
      · rw [show v i = u (i-2) by simp [v,h.le.not_gt,show ¬i < j+2 by omega],
          show i+1-2 = i-2+1 by omega]
        exact ho _ (by omega)
  · intro i hi hne'
    by_cases h : i = j+1
    · rw [h,he',hz,mul_zero,zero_add]
      exact hv _ (by omega) (by omega) (by omega)
    by_cases h' : i+1 = j
    · rw [h',he,hz,mul_zero,add_zero]
      exact hv _ (by omega) hne' h
    exact add_pos (hv _ (by omega) hne' h) (hv _ (by omega) h' (by omega))

theorem Samples.double (h : Samples f m) (hd : Differentiable ℝ f)
    (hd' : Differentiable ℝ (deriv f)) (hx : x ∈ Icc (-1:ℝ) 1)
    (hz : f x = 0) (hz' : deriv f x = 0) : Samples (deriv (deriv f)) m := by
  obtain ⟨s,v,j,hj,hj',hm,ho,hs⟩ := h.insert hx hz
  have he (i : ℕ) : ∃ t, i < m+1 → t ∈ Icc (v i) (v (i+1)) ∧
      0 ≤ -s * (-1)^i * deriv f t ∧ (i ≠ j →
        t ∈ Ioo (v i) (v (i+1)) ∧ 0 < -s * (-1)^i * deriv f t) := by
    by_cases hi : i < m+1
    · by_cases hi' : i = j
      · subst i
        exact ⟨x,fun _ => by simp [hj,hj',hz']⟩
      obtain ⟨t,ht,ht'⟩ := signed_mvt hd (ho i hi hi') i (hs i hi hi')
      exact ⟨t,fun _ => ⟨Ioo_subset_Icc_self ht,ht'.le,fun _ => ⟨ht,ht'⟩⟩⟩
    · exact ⟨0,fun h' => (hi h').elim⟩
  choose t ht using he
  apply weak_step (s := -s) (u := t) hd'
  · intro i hi
    exact ⟨(hm i (by omega)).1.trans (ht i hi).1.1,
      (ht i hi).1.2.trans (hm (i+1) (by omega)).2⟩
  · intro i hi
    by_cases h : i = j
    · exact (ht i (by omega)).1.2.trans_lt ((ht (i+1) (by omega)).2.2 (by omega)).1.1
    · exact ((ht i (by omega)).2.2 h).1.2.trans_le (ht (i+1) (by omega)).1.1
  · intro i hi
    by_cases h : i = j
    · exact add_pos_of_nonneg_of_pos (ht i (by omega)).2.1
        ((ht (i+1) (by omega)).2.2 (by omega)).2
    · exact add_pos_of_pos_of_nonneg ((ht i (by omega)).2.2 h).2 (ht (i+1) (by omega)).2.1

#print axioms Samples.double
end KiwiLean.R411.Alternation
