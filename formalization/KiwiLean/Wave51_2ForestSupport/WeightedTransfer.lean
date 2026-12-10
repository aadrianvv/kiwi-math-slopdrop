import KiwiLean.Wave51_2ForestSupport.ConditionalLimit

namespace KiwiLean.Wave51_2
open Filter Topology

theorem blockCard_pos (h : List ℤ) (m : ℕ) (hm : 0 < m) (hn : 0 < h.length)
    (hs : h.sum = -(m : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a) :
    0 < qcard (BlockClass m h) := by
  have H := blocks_cast_count h m hn hs ha
  have Hpos : 0 < (m : ℚ) * qcard (PermWords h) :=
    mul_pos (by exact_mod_cast hm) (permWords_card_pos h)
  by_contra! hzero
  have Hd : (0 : ℚ) ≤ h.length := by positivity
  have hbad := mul_nonpos_of_nonneg_of_nonpos Hd hzero
  linarith

theorem forest_big_tree_failure_bound (h : List ℤ) (m : ℕ) (hmn : m < h.length)
    (hm : 0 < m) (hs : h.sum = -(m : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a) :
    1 - forestPmf h m (m-1) ≤
      ((m-1 : ℕ) : ℚ) * (1 - (h.count (-1) : ℚ) / ((h.length-1 : ℕ) : ℚ)) := by
  classical
  have hN := blockCard_pos h m hm (by omega) hs ha
  let d := m-1
  let A := BlockClass m h
  let C := qcard A
  have hc : 0 < C := hN
  have hk : ∀ w : A, (leafTrees w).card ≤ d := fun w => by
    have := leafTrees_lt hmn w
    dsimp [d]
    omega
  by_cases hm1 : m = 1
  · subst m
    rw [one_nonsingleton_probability h 1 hmn hm hs ha]
    simp
  have sumCard : ∑ _w : A, (1 : ℚ) = C := by
    simp [C,qcard,Nat.card_eq_fintype_card]
  have hmoment :
      (∑ w : A, ((leafTrees w).card : ℚ)) / C =
        (d : ℚ) * (h.count (-1) : ℚ) / ((h.length-1 : ℕ) : ℚ) := by
    have H := forest_binomial_moment h m 1 (by omega) hs ha (by omega)
    simpa [C,A,d,Nat.choose_one_right] using H
  have Hmean :
      (∑ w : A, (if (leafTrees w).card = d then (0 : ℚ) else 1)) ≤
        (∑ w : A, ((d : ℚ) - ((leafTrees w).card : ℚ))) := by
    apply Finset.sum_le_sum
    intro w _
    have hkw := hk w
    split_ifs with he
    · simp [he]
    · have hlt : (leafTrees w).card + 1 ≤ d := by omega
      exact (le_sub_iff_add_le).2 (by exact_mod_cast (show 1 + (leafTrees w).card ≤ d by omega))
  have Hs :
      (∑ w : A, (if (leafTrees w).card = d then (0 : ℚ) else 1)) =
        C - qcard {w : A // (leafTrees w).card = d} := by
    rw [qcard_subtype_sum, ← sumCard, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro w _
    split_ifs <;> norm_num
  have Hsum : (∑ w : A, (d : ℚ)) = C * (d : ℚ) := by
    calc
      _ = ∑ w : A, (1 : ℚ) * (d : ℚ) := by simp
      _ = _ := by rw [← Finset.sum_mul,sumCard]
  rw [Hs, Finset.sum_sub_distrib,Hsum] at Hmean
  have hM := div_le_div_of_nonneg_right Hmean hc.le
  rw [sub_div, div_self hc.ne', sub_div] at hM
  have hh : C * (d : ℚ) / C = d := by field_simp
  rw [hh,hmoment] at hM
  change 1 - qcard {w : A // (leafTrees w).card = d} / C ≤ _
  dsimp [d] at hM ⊢
  linarith [((mul_div_assoc ((m-1 : ℕ) : ℚ) (h.count (-1) : ℚ) ((h.length-1 : ℕ) : ℚ)))]

end KiwiLean.Wave51_2


namespace KiwiLean.Wave51_2
open Filter Topology

theorem forestPmf_le_one (h : List ℤ) (m j : ℕ) : forestPmf h m j ≤ 1 := by
  classical
  unfold forestPmf qcard
  by_cases hn : Nat.card (BlockClass m h) = 0
  · rw [hn,Nat.cast_zero,div_zero]
    norm_num
  · have H := Nat.card_le_card_of_injective
      (f := fun x : {w : BlockClass m h // (leafTrees w).card = j} => x.val)
      Subtype.val_injective
    have Hpos : (0 : ℚ) < Nat.card (BlockClass m h) := by
      exact_mod_cast Nat.pos_of_ne_zero hn
    rw [div_le_one Hpos]
    exact_mod_cast H

section WeightedMixture

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)]

noncomputable def stateAverage (w x : ∀ n, ι n → ℝ) (n : ℕ) : ℝ :=
  ∑ i : ι n, w n i * x n i

theorem normalized_average_le (w x : ∀ n, ι n → ℝ) (n : ℕ)
    (hw : ∀ i, 0 ≤ w n i) (hs : ∑ i, w n i = 1) (hx : ∀ i, x n i ≤ 1) :
    stateAverage w x n ≤ 1 := by
  unfold stateAverage
  conv_rhs => rw [← hs]
  apply Finset.sum_le_sum
  intro i _
  exact mul_le_of_le_one_right (hw i) (hx i)

theorem weighted_forest_transfer_expected_leaves (h : ∀ n, ι n → List ℤ) (m : ℕ)
    (hm : 0 < m) (w : ∀ n, ι n → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (hsw : ∀ n, ∑ i, w n i = 1)
    (hadm : ∀ᶠ n in Filter.atTop, ∀ i, m < (h n i).length ∧
      (h n i).sum = -(m : ℤ) ∧ ∀ a ∈ h n i, -1 ≤ a)
    (hleaves : Filter.Tendsto
      (stateAverage w (fun n i => ((h n i).count (-1) : ℝ) / (((h n i).length-1 : ℕ) : ℝ)))
      Filter.atTop (𝓝 1)) :
    Filter.Tendsto (stateAverage w (fun n i => (forestPmf (h n i) m (m-1) : ℝ))) Filter.atTop (𝓝 1) := by
  let L (n : ℕ) (i : ι n) := ((h n i).count (-1) : ℝ) / (((h n i).length-1 : ℕ) : ℝ)
  let P (n : ℕ) (i : ι n) := (forestPmf (h n i) m (m-1) : ℝ)
  let d : ℝ := ((m-1 : ℕ) : ℝ)
  change Filter.Tendsto (stateAverage w P) Filter.atTop (𝓝 1)
  have Upper : ∀ n, stateAverage w P n ≤ 1 := by
    intro n
    exact normalized_average_le w P n (hw n) (hsw n) (fun i => by dsimp [P]; exact_mod_cast forestPmf_le_one (h n i) m (m-1))
  have Lower : ∀ᶠ n in Filter.atTop, 1-d*(1-stateAverage w L n) ≤ stateAverage w P n := by
    filter_upwards [hadm] with n hn
    have hsums : stateAverage w (fun n i => 1-d*(1-L n i)) n =
        1-d*(1-stateAverage w L n) := by
      unfold stateAverage
      simp only [mul_sub,Finset.sum_sub_distrib,mul_one,← mul_assoc, mul_comm _ d]
      simp_rw [mul_assoc, ← Finset.mul_sum,hsw,mul_one]
    rw [← hsums]
    apply Finset.sum_le_sum
    intro i _
    have H := forest_big_tree_failure_bound (h n i) m (hn i).1 hm (hn i).2.1 (hn i).2.2
    have H' : 1 - P n i ≤ d * (1-L n i) := by
      dsimp [P,L,d]
      have HR := (Rat.cast_le (K := ℝ)).mpr H
      push_cast at HR
      exact HR
    exact mul_le_mul_of_nonneg_left (by linarith) (hw n i)
  have Hl : Filter.Tendsto (fun n => 1-d*(1-stateAverage w L n)) Filter.atTop (𝓝 1) := by
    have H0 := tendsto_const_nhds.sub hleaves (a := (1 : ℝ))
    have H1 := H0.const_mul d
    have H2 := tendsto_const_nhds.sub H1 (a := (1 : ℝ))
    simpa using H2
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' Hl tendsto_const_nhds Lower
    (Filter.Eventually.of_forall Upper)

end WeightedMixture
end KiwiLean.Wave51_2


namespace KiwiLean.Wave51_2
open Filter Topology

section BoundedConcentration

variable {ι : ℕ → Type} [∀ n, Fintype (ι n)]

noncomputable def lowerTail (w x : ∀ n, ι n → ℝ) (ε : ℝ) (n : ℕ) : ℝ := by
  classical
  exact ∑ i : ι n, if x n i ≤ 1-ε then w n i else 0

theorem bounded_average_from_lower_tail (w x : ∀ n, ι n → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (hs : ∀ n, ∑ i, w n i = 1)
    (hx : ∀ᶠ n in atTop, ∀ i, 0 ≤ x n i ∧ x n i ≤ 1)
    (ht : ∀ ε > 0, Tendsto (lowerTail w x ε) atTop (𝓝 0)) :
    Tendsto (stateAverage w x) atTop (𝓝 1) := by
  classical
  apply Metric.tendsto_nhds.2
  intro ε hε
  have Hε : 0 < ε/2 := by positivity
  have hsmall : ∀ᶠ n in atTop, |lowerTail w x (ε/2) n| < ε/2 := by
    have H := (Metric.tendsto_nhds.mp (ht (ε/2) Hε)) (ε/2) Hε
    simpa [Real.dist_eq] using H
  filter_upwards [hx,hsmall] with n hn htail
  have hupper := normalized_average_le w x n (hw n) (hs n) (fun i => (hn i).2)
  have H : 1 - stateAverage w x n ≤ ε/2 + lowerTail w x (ε/2) n := by
    have Hone : (∑ i : ι n, w n i * (ε/2)) = ε/2 := by
      rw [← Finset.sum_mul, hs,one_mul]
    unfold stateAverage lowerTail
    conv_lhs => rw [← hs n, ← Finset.sum_sub_distrib]
    conv_rhs => rw [← Hone, ← Finset.sum_add_distrib]
    apply Finset.sum_le_sum
    intro i _
    split_ifs with h
    · have h0 := mul_nonneg (hw n i) (hn i).1
      have h1 := mul_nonneg (hw n i) Hε.le
      linarith
    · have hp : (1 - x n i) ≤ ε/2 := by linarith
      have H := mul_le_mul_of_nonneg_left hp (hw n i)
      rw [mul_sub,mul_one] at H
      linarith
  rw [Real.dist_eq, abs_of_nonpos (by linarith)]
  have he := (abs_lt.mp htail).2
  linarith

theorem weighted_forest_transfer_in_probability (h : ∀ n, ι n → List ℤ) (m : ℕ)
    (hm : 0 < m) (w : ∀ n, ι n → ℝ)
    (hw : ∀ n i, 0 ≤ w n i) (hsw : ∀ n, ∑ i, w n i = 1)
    (hadm : ∀ᶠ n in atTop, ∀ i, m < (h n i).length ∧
      (h n i).sum = -(m : ℤ) ∧ ∀ a ∈ h n i, -1 ≤ a)
    (hleaves : ∀ ε > 0, Tendsto (lowerTail w
      (fun n i => ((h n i).count (-1) : ℝ) / (((h n i).length-1 : ℕ) : ℝ)) ε) atTop (𝓝 0)) :
    Tendsto (stateAverage w (fun n i => (forestPmf (h n i) m (m-1) : ℝ))) atTop (𝓝 1) := by
  apply weighted_forest_transfer_expected_leaves h m hm w hw hsw hadm
  apply bounded_average_from_lower_tail _ _ hw hsw _ hleaves
  filter_upwards [hadm] with n hn i
  have H := histogram_leaves_lt (h n i) m (hn i).1 (hn i).2.1
  have Hp : (0 : ℝ) < (((h n i).length - 1 : ℕ) : ℝ) := by
    exact_mod_cast (show 0 < (h n i).length - 1 by have := (hn i).1; omega)
  exact ⟨by positivity, (div_le_one Hp).2 (by exact_mod_cast H)⟩

end BoundedConcentration
end KiwiLean.Wave51_2

