import KiwiLean.Wave51_2ForestSupport.Prescribed

namespace KiwiLean.Wave51_2

/-- The binomial moments determine the complete finite law, not just a few moments. -/
theorem binomial_moments_injective (m : ℕ) {f g : ℕ → ℚ}
    (he : ∀ k ≤ m, (∑ j ∈ Finset.range (m+1), (j.choose k : ℚ) * f j) =
      ∑ j ∈ Finset.range (m+1), (j.choose k : ℚ) * g j) :
    ∀ j ≤ m, f j = g j := by
  have hd (d : ℕ) : ∀ k ≤ m, m-k = d → f k = g k := by
    induction d using Nat.strong_induction_on with
    | h d ih =>
      intro k hkm hk
      have hs := he k hkm
      have hzero : (∑ j ∈ Finset.range (m+1),
          ((j.choose k : ℚ) * f j - (j.choose k : ℚ) * g j)) = 0 := by
        rw [Finset.sum_sub_distrib, hs, sub_self]
      rw [Finset.sum_eq_single k] at hzero
      · simpa using (sub_eq_zero.mp (show f k - g k = 0 by simpa using hzero))
      · intro j hj hjk
        have hjm : j ≤ m := by simpa only [Finset.mem_range, Nat.lt_succ_iff] using hj
        by_cases hb : j < k
        · simp [Nat.choose_eq_zero_of_lt hb]
        · have hv : m-j < d := by omega
          rw [ih (m-j) hv j hjm rfl, sub_self]
      · intro no
        exact (no (Finset.mem_range.mpr (by omega))).elim
  exact fun j hj => hd (m-j) j hj rfl

instance (m : ℕ) (h : List ℤ) : Finite (BlockClass m h) :=
  Finite.of_injective _ (blocksWordsEquiv h m).injective

noncomputable instance (m : ℕ) (h : List ℤ) : Fintype (BlockClass m h) :=
  Fintype.ofFinite _

theorem qcard_subtype_sum {α : Type} [Fintype α] (P : α → Prop) [DecidablePred P] :
    qcard {x // P x} = ∑ x : α, if P x then (1 : ℚ) else 0 := by
  unfold qcard
  rw [Nat.card_eq_fintype_card, Fintype.card_subtype, Finset.card_filter, Nat.cast_sum]
  simp

theorem forest_binomial_count (h : List ℤ) (m k : ℕ) :
    (∑ w : BlockClass m h, ((leafTrees w).card.choose k : ℚ)) =
      ∑ S ∈ (Finset.univ : Finset (Fin m)).powersetCard k,
        qcard {w : BlockClass m h // S ⊆ leafTrees w} := by
  classical
  simp_rw [qcard_subtype_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl
  intro w _
  let U := (Finset.univ : Finset (Fin m)).powersetCard k
  let L := (leafTrees w).powersetCard k
  have H : U.filter (fun S => S ⊆ leafTrees w) = L := by
    ext S
    simp [U,L, Finset.mem_powersetCard, and_comm]
  change ((leafTrees w).card.choose k : ℚ) = ∑ S ∈ U, if S ⊆ leafTrees w then 1 else 0
  rw [← Finset.sum_filter, H]
  simp [L]

theorem forest_binomial_moment (h : List ℤ) (m k : ℕ)
    (hn : m ≤ h.length) (hs : h.sum = -(m : ℤ)) (ha : ∀ a ∈ h, -1 ≤ a)
    (hk : k < m) :
    (∑ w : BlockClass m h, ((leafTrees w).card.choose k : ℚ)) /
    qcard (BlockClass m h) =
      ((m-1).choose k : ℚ) * ((h.count (-1)).choose k : ℚ) /
      ((h.length-1).choose k : ℚ) := by
  classical
  rw [forest_binomial_count, Finset.sum_div]
  let q := ((m-k : ℕ) : ℚ) / (m : ℚ) * ((h.count (-1)).choose k : ℚ) /
      ((h.length-1).choose k : ℚ)
  calc
    _ = ∑ _S ∈ (Finset.univ : Finset (Fin m)).powersetCard k, q := by
      apply Finset.sum_congr rfl
      intro S hS
      have hh := (Finset.mem_powersetCard.mp hS).2
      simpa only [hh,q] using subset_singleton_probability h m hn hs ha S (hh.symm ▸ hk)
    _ = (m.choose k : ℚ) * q := by simp
    _ = _ := by
      have hm : 0 < m := by omega
      obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt hm)
      have H : (j.choose k : ℚ) * (j+1 : ℚ) = ((j+1).choose k : ℚ) * ((j+1-k : ℕ) : ℚ) := by
        exact_mod_cast Nat.choose_mul_succ_eq j k
      have hN : (((h.length-1).choose k : ℕ) : ℚ) ≠ 0 := by
        exact_mod_cast (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      dsimp [q]
      push_cast
      field_simp
      linear_combination - ((h.count (-1)).choose k : ℚ) * H

theorem hypergeom_moment_nat (N L d k : ℕ) (hL : L ≤ N) (hd : d ≤ N) (hk : k ≤ d) :
    (∑ j ∈ Finset.range (d+1), j.choose k * L.choose j * (N-L).choose (d-j)) *
      N.choose k =
      d.choose k * L.choose k * N.choose d := by
  by_cases h : k ≤ L
  · have eq1 : d+1 = k + (d-k+1) := by omega
    conv_lhs => arg 1; rw [eq1, Finset.sum_range_add]
    have zero_part :
        ∑ x ∈ Finset.range k, x.choose k * L.choose x * (N-L).choose (d-x) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      simp [Nat.choose_eq_zero_of_lt (Finset.mem_range.mp hi)]
    rw [zero_part,zero_add]
    have eq2 :
        (∑ x ∈ Finset.range (d-k+1),
          (k+x).choose k * L.choose (k+x) * (N-L).choose (d-(k+x))) =
        L.choose k * (N-k).choose (d-k) := by
      have hv : (L-k)+(N-L) = N-k := by omega
      rw [← hv, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk, Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro j _
      have hR : d - (k+j) = d-k-j := by omega
      have hc := Nat.choose_mul (n := L) (k := k+j) (s := k) (by omega)
      rw [hR]
      have hsub : k+j-k = j := by omega
      rw [hsub] at hc
      rw [mul_comm ((k+j).choose k), hc, mul_assoc]
    rw [eq2, mul_assoc, mul_comm ((N-k).choose (d-k)), ← Nat.choose_mul hk]
    ring
  · have H : L.choose k = 0 := Nat.choose_eq_zero_of_lt (by omega)
    rw [H,mul_zero,zero_mul]
    have Hz :
        ∑ j ∈ Finset.range (d+1), j.choose k * L.choose j * (N-L).choose (d-j) = 0 := by
      apply Finset.sum_eq_zero
      intro j _
      by_cases hj : j < k
      · simp [Nat.choose_eq_zero_of_lt hj]
      · simp [Nat.choose_eq_zero_of_lt (show L < j by omega)]
    rw [Hz,zero_mul]

end KiwiLean.Wave51_2
