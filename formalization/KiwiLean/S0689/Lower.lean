module

public import KiwiLean.S0689.Factorial

@[expose] public section

namespace KiwiLean.S0689

noncomputable section

def generatorRatio (i : ℕ) : ℝ := (generator i : ℝ) * (i + 1 : ℝ)

theorem generator_nonneg (i : ℕ) : 0 ≤ generator i := by
  have h := Nat.factorial_pos (i + 2)
  dsimp [generator]
  omega

theorem one_le_generator (i : ℕ) : 1 ≤ generator i := by
  have h : 1 < (i + 2).factorial := Nat.one_lt_factorial.mpr (by omega)
  dsimp [generator]
  omega

theorem generator_mono : Monotone generator := by
  intro a b hab
  have h := Nat.factorial_le (Nat.add_le_add_right hab 2)
  have h' : (((a + 2).factorial : ℕ) : ℤ) ≤ (((b + 2).factorial : ℕ) : ℤ) := by
    exact_mod_cast h
  dsimp [generator]
  omega

theorem generatorRatio_mono : Monotone generatorRatio := by
  intro a b hab
  have hg : (generator a : ℝ) ≤ (generator b : ℝ) := by
    exact_mod_cast generator_mono hab
  have hf : (a + 1 : ℝ) ≤ (b + 1 : ℝ) := by
    exact_mod_cast (Nat.add_le_add_right hab 1)
  dsimp [generatorRatio]
  exact mul_le_mul hg hf (by positivity) (by exact_mod_cast generator_nonneg b)

theorem generator_eq_ratio_mul_weight (i : ℕ) :
    (generator i : ℝ) = generatorRatio i * weight i := by
  dsimp [generatorRatio, weight]
  field_simp

theorem generatorRatio_pred_add_one_le {i : ℕ} (hi : 1 ≤ i) :
    generatorRatio (i - 1) + 1 ≤ (generator i : ℝ) := by
  have hrec := generator_sub_mul_generator_pred hi
  have hrecR : (generator i : ℝ) - (i + 2 : ℕ) * generator (i - 1) = (i + 1 : ℕ) := by
    exact_mod_cast hrec
  have hnonneg : (0 : ℝ) ≤ generator (i - 1) := by exact_mod_cast generator_nonneg (i - 1)
  dsimp [generatorRatio]
  rw [Nat.cast_sub hi]
  push_cast at hrecR ⊢
  nlinarith

theorem generator_sub_one_le_abs {i : ℕ} {a : ℤ} (ha : a ≠ 0) :
    (generator i : ℝ) - 1 ≤ |1 - (a : ℝ) * (generator i : ℝ)| := by
  have hg : (1 : ℝ) ≤ generator i := by exact_mod_cast one_le_generator i
  have hg0 : (0 : ℝ) ≤ generator i := by linarith
  rcases lt_or_gt_of_ne ha with ha | ha
  · have ha' : a ≤ -1 := by omega
    have ha0 : (0 : ℝ) ≤ -(a : ℝ) := by exact_mod_cast (show 0 ≤ -a by omega)
    have ha1 : (1 : ℝ) ≤ -(a : ℝ) := by exact_mod_cast (show 1 ≤ -a by omega)
    have hprod : (0 : ℝ) ≤ (-(a : ℝ) - 1) * generator i :=
      mul_nonneg (by linarith) hg0
    have hnonneg : (0 : ℝ) ≤ 1 - (a : ℝ) * generator i := by
      nlinarith [mul_nonneg ha0 hg0]
    rw [abs_of_nonneg hnonneg]
    nlinarith
  · have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast (show 1 ≤ a by omega)
    have hprod : (0 : ℝ) ≤ ((a : ℝ) - 1) * generator i :=
      mul_nonneg (by linarith) hg0
    have hnonpos : 1 - (a : ℝ) * generator i ≤ 0 := by
      nlinarith [mul_nonneg (show (0 : ℝ) ≤ a by linarith) hg0]
    rw [abs_of_nonpos hnonpos]
    nlinarith

theorem generatorRatio_pred_pos {i : ℕ} (hi : 1 ≤ i) : 0 < generatorRatio (i - 1) := by
  have hg : (1 : ℝ) ≤ generator (i - 1) := by exact_mod_cast one_le_generator (i - 1)
  have hiR : (0 : ℝ) < i := by exact_mod_cast (show 0 < i by omega)
  dsimp [generatorRatio]
  rw [Nat.cast_sub hi]
  push_cast
  nlinarith

theorem representationCost_eq_sum_real (c : ℕ →₀ ℤ) :
    representationCost c = ∑ i ∈ c.support, weight i * |(c i : ℝ)| := by
  unfold representationCost Finsupp.sum
  apply Finset.sum_congr rfl
  intro i hi
  push_cast
  rfl

theorem weightedSum_eq_add_erase (c : ℕ →₀ ℤ) {i : ℕ} (hi : i ∈ c.support) :
    weightedSum c = (∑ j ∈ c.support.erase i, c j * generator j) + c i * generator i := by
  unfold weightedSum Finsupp.sum
  rw [← Finset.sum_erase_add _ _ hi]

theorem representationCost_eq_add_erase (c : ℕ →₀ ℤ) {i : ℕ} (hi : i ∈ c.support) :
    representationCost c =
      (∑ j ∈ c.support.erase i, weight j * |(c j : ℝ)|) + weight i * |(c i : ℝ)| := by
  rw [representationCost_eq_sum_real]
  exact (Finset.sum_erase_add _ _ hi).symm

theorem abs_sum_generator_le_ratio_mul_cost {i : ℕ} (hi : 1 ≤ i)
    (s : Finset ℕ) (hs : ∀ j ∈ s, j < i) (c : ℕ → ℤ) :
    |∑ j ∈ s, (c j : ℝ) * (generator j : ℝ)| ≤
      generatorRatio (i - 1) * (∑ j ∈ s, weight j * |(c j : ℝ)|) := by
  calc
    |∑ j ∈ s, (c j : ℝ) * (generator j : ℝ)| ≤
        ∑ j ∈ s, |(c j : ℝ) * (generator j : ℝ)| :=
      Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j ∈ s, (weight j * |(c j : ℝ)|) * generatorRatio j := by
      apply Finset.sum_congr rfl
      intro j hj
      rw [abs_mul, abs_of_nonneg (show (0 : ℝ) ≤ generator j by
        exact_mod_cast generator_nonneg j), generator_eq_ratio_mul_weight]
      ring
    _ ≤ ∑ j ∈ s, (weight j * |(c j : ℝ)|) * generatorRatio (i - 1) := by
      apply Finset.sum_le_sum
      intro j hj
      apply mul_le_mul_of_nonneg_left _ (mul_nonneg (by dsimp [weight]; positivity) (abs_nonneg _))
      exact generatorRatio_mono (show j ≤ i - 1 by have := hs j hj; omega)
    _ = generatorRatio (i - 1) * (∑ j ∈ s, weight j * |(c j : ℝ)|) := by
      rw [mul_comm (generatorRatio (i - 1)), Finset.sum_mul]

theorem one_le_representationCost_of_max {c : ℕ →₀ ℤ} {i : ℕ}
    (hi : i ∈ c.support) (hmax : ∀ j ∈ c.support, j ≤ i) (hi1 : 1 ≤ i)
    (hc : weightedSum c = 1) : 1 ≤ representationCost c := by
  let s : Finset ℕ := c.support.erase i
  have hs : ∀ j ∈ s, j < i := by
    intro j hj
    have hne := Finset.ne_of_mem_erase hj
    have hle := hmax j (Finset.mem_of_mem_erase hj)
    omega
  have hsum := weightedSum_eq_add_erase c hi
  rw [hc] at hsum
  have hsumR : (∑ j ∈ s, (c j : ℝ) * (generator j : ℝ)) =
      1 - (c i : ℝ) * (generator i : ℝ) := by
    have hcast := congrArg (fun z : ℤ => (z : ℝ)) hsum
    push_cast at hcast
    dsimp [s]
    linarith
  have htop := generator_sub_one_le_abs (i := i) (a := c i) (Finsupp.mem_support_iff.mp hi)
  rw [← hsumR] at htop
  have hkey := generatorRatio_pred_add_one_le hi1
  have hratio : generatorRatio (i - 1) ≤
      |∑ j ∈ s, (c j : ℝ) * (generator j : ℝ)| := by linarith
  have hEarlier := abs_sum_generator_le_ratio_mul_cost hi1 s hs c
  have hRpos := generatorRatio_pred_pos hi1
  have hcost : 1 ≤ ∑ j ∈ s, weight j * |(c j : ℝ)| := by
    apply le_of_mul_le_mul_left (a := generatorRatio (i - 1)) _ hRpos
    calc
      generatorRatio (i - 1) * 1 = generatorRatio (i - 1) := by ring
      _ ≤ |∑ j ∈ s, (c j : ℝ) * (generator j : ℝ)| := hratio
      _ ≤ generatorRatio (i - 1) * (∑ j ∈ s, weight j * |(c j : ℝ)|) := hEarlier
  rw [representationCost_eq_add_erase c hi]
  have htopnonneg : 0 ≤ weight i * |(c i : ℝ)| :=
    mul_nonneg (by dsimp [weight]; positivity) (abs_nonneg _)
  dsimp [s] at hcost
  linarith

theorem one_le_representationCost {c : ℕ →₀ ℤ} (hc : weightedSum c = 1) :
    1 ≤ representationCost c := by
  have hsne : c.support.Nonempty := by
    by_contra h
    have hc0 : c = 0 := Finsupp.support_eq_empty.mp (Finset.not_nonempty_iff_eq_empty.mp h)
    subst c
    simp [weightedSum] at hc
  let i : ℕ := c.support.max' hsne
  have hi : i ∈ c.support := Finset.max'_mem _ hsne
  have hmax : ∀ j ∈ c.support, j ≤ i := by
    intro j hj
    exact Finset.le_max' _ j hj
  by_cases hi0 : i = 0
  · rw [hi0] at hi hmax
    have hsupport : c.support = {0} := by
      apply Finset.Subset.antisymm
      · intro j hj
        have hle := hmax j hj
        simp only [Finset.mem_singleton]
        omega
      · exact Finset.singleton_subset_iff.mpr hi
    unfold weightedSum Finsupp.sum at hc
    rw [hsupport] at hc
    simp [generator_zero] at hc
    rw [representationCost_eq_sum_real, hsupport]
    simp [hc, weight]
  · exact one_le_representationCost_of_max hi hmax (by omega) hc

theorem one_le_gleasonNorm_one : 1 ≤ gleasonNorm 1 := by
  unfold gleasonNorm
  apply le_csInf
  · exact ⟨representationCost (Finsupp.single 0 1), Finsupp.single 0 1,
      weightedSum_single_zero 1, rfl⟩
  · rintro r ⟨c, hc, rfl⟩
    exact one_le_representationCost hc

theorem gleasonNorm_one : gleasonNorm 1 = 1 :=
  le_antisymm (gleasonNorm_le_one 1) one_le_gleasonNorm_one

theorem gleasonNorm_zero : gleasonNorm 0 = 0 := by
  apply le_antisymm
  · have h := gleasonNorm_le_of_weightedSum (x := 0) (c := 0) (by simp [weightedSum])
    simpa [representationCost] using h
  · exact gleasonNorm_nonneg 0

noncomputable def factorialDiameter : ℝ :=
  sSup (Set.range fun p : ℤ × ℤ => gleasonNorm (p.1 - p.2))

theorem factorialDiameter_eq_one : factorialDiameter = 1 := by
  have hbdd : BddAbove (Set.range fun p : ℤ × ℤ => gleasonNorm (p.1 - p.2)) := by
    refine ⟨1, ?_⟩
    rintro _ ⟨p, rfl⟩
    exact gleasonNorm_le_one _
  apply le_antisymm
  · unfold factorialDiameter
    apply csSup_le (Set.range_nonempty _)
    rintro _ ⟨p, rfl⟩
    exact gleasonNorm_le_one _
  · unfold factorialDiameter
    have h := le_csSup hbdd (show gleasonNorm (((1, 0) : ℤ × ℤ).1 - ((1, 0) : ℤ × ℤ).2) ∈
      Set.range (fun p : ℤ × ℤ => gleasonNorm (p.1 - p.2)) from ⟨(1, 0), rfl⟩)
    simpa [gleasonNorm_one] using h

end

end KiwiLean.S0689
