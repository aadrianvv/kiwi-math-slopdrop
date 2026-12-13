module

public import KiwiLean.P6a.GraphEntropyBasic

/-!
Sample with replacement by giving each function from the index set to the
vertex set the same weight. Resampling a coordinate is a permutation of
the sample and one auxiliary vertex. This gives both the mean identity
and the cancellation of terms with disjoint indices in the second moment.
-/

@[expose] public section
namespace KiwiLean.P6a
open Finset Function

variable {V : Type} [Fintype V] {m : ℕ}

private lemma resample (i : Fin m) (F : (Fin m → V) → ℝ) :
    (Fintype.card V : ℝ) * (∑ f, F f) =
      ∑ f : Fin m → V, ∑ v : V, F (update f i v) := by
  let s (p : (Fin m → V) × V) := (update p.1 i p.2, p.1 i)
  have hs : Involutive s := by
    rintro ⟨f, v⟩
    simp [s, update_idem]
  have h := Equiv.sum_comp (hs.toPerm s) (fun p ↦ F p.1)
  change (∑ p : (Fin m → V) × V, F (update p.1 i p.2)) = ∑ p : (Fin m → V) × V, F p.1 at h
  rw [Fintype.sum_prod_type, Fintype.sum_prod_type] at h
  simpa only [sum_const, nsmul_eq_mul, card_univ, ← mul_sum] using h.symm

variable [Nonempty V]

/-- Expected sum of a function over the sample, counting repetitions. -/
theorem sample_mean (m : ℕ) (u : V → ℝ) :
    (∑ f : Fin m → V, ∑ i, u (f i)) / (Fintype.card (Fin m → V) : ℝ) =
      m * ((∑ v, u v) / Fintype.card V) := by
  have he (i : Fin m) : (Fintype.card V : ℝ) * (∑ f : Fin m → V, u (f i)) =
      (Fintype.card (Fin m → V) : ℝ) * ∑ v, u v := by
    rw [resample i]
    simp only [update_self, sum_const, nsmul_eq_mul, card_univ]
  rw [sum_comm, ← mul_div_assoc, div_eq_div_iff (by positivity) (by positivity), mul_comm _ (Fintype.card V : ℝ)]
  rw [mul_sum]
  simp_rw [he]
  rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]
  ring

variable (G : SimpleGraph V) [DecidableRel G.Adj]

private noncomputable def centered (x y : V) : ℝ :=
  (if ¬ G.Adj x y then 1 else 0) - density G

private lemma centered_sum : (∑ x : V, ∑ y : V, centered G x y) = 0 := by
  rw [← Fintype.sum_prod_type (fun p : V × V ↦ centered G p.1 p.2)]
  unfold centered
  rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod,
    Nat.cast_mul, ← sq, density, mul_div_cancel₀ _ (by positivity), sub_self]

private lemma centered_bound (x y : V) : |centered G x y| ≤ 1 := by
  have h₀ : 0 ≤ density G := by unfold density; positivity
  have h₁ : density G ≤ 1 := by
    unfold density
    rw [div_le_iff₀ (by positivity), one_mul]
    have h := card_filter_le univ (fun ij : V × V ↦ ¬ G.Adj ij.1 ij.2)
    rw [card_univ, Fintype.card_prod, ← sq] at h
    exact_mod_cast h
  unfold centered
  rw [abs_le]
  split <;> constructor <;> linarith

omit [Nonempty V] in
private lemma centered_sample (hm : 0 < m) (f : Fin m → V) :
    (∑ i, ∑ j, centered G (f i) (f j)) =
      (m : ℝ) ^ 2 * (density (G.comap f) - density G) := by
  rw [← Fintype.sum_prod_type (fun p : Fin m × Fin m ↦ centered G (f p.1) (f p.2))]
  unfold centered
  rw [sum_sub_distrib, sum_boole, sum_const, nsmul_eq_mul, card_univ, Fintype.card_prod,
    Fintype.card_fin, Nat.cast_mul, ← sq, mul_sub, density, density, Fintype.card_fin,
    mul_div_cancel₀ _ (by positivity)]
  rfl

private lemma disjoint_sum {i j k l : Fin m}
    (hij : i ≠ j) (hik : i ≠ k) (hil : i ≠ l) (hjk : j ≠ k) (hjl : j ≠ l) :
    (∑ f : Fin m → V, centered G (f i) (f j) * centered G (f k) (f l)) = 0 := by
  have hn : (Fintype.card V : ℝ) ≠ 0 := by positivity
  apply mul_left_cancel₀ hn
  rw [mul_zero, resample i, sum_comm]
  apply mul_left_cancel₀ hn
  rw [mul_zero, mul_sum]
  simp_rw [resample j]
  rw [sum_comm]
  simp only [update_self, update_of_ne hij.symm, update_of_ne hik.symm,
    update_of_ne hil.symm, update_of_ne hjk.symm, update_of_ne hjl.symm,
    ← sum_mul, centered_sum, zero_mul, sum_const_zero]

private def matchesIndex (i j : Fin m) : ℝ := if i = j then 1 else 0

private lemma matches_nonneg (i j : Fin m) : 0 ≤ matchesIndex i j := by
  unfold matchesIndex
  split <;> norm_num

private def collisions (i j k l : Fin m) : ℝ :=
  matchesIndex i j + matchesIndex i k + matchesIndex i l +
    matchesIndex j k + matchesIndex j l + matchesIndex k l

private lemma collision_total (m : ℕ) :
    (∑ i, ∑ j, ∑ k, ∑ l : Fin m, collisions i j k l) = 6 * (m : ℝ) ^ 3 := by
  simp only [collisions, sum_add_distrib]
  simp [matchesIndex]
  ring

private lemma covariance_le (i j k l : Fin m) :
    (∑ f : Fin m → V, centered G (f i) (f j) * centered G (f k) (f l)) ≤
      (Fintype.card (Fin m → V) : ℝ) * collisions i j k l := by
  have h₁ := matches_nonneg i j
  have h₂ := matches_nonneg i k
  have h₃ := matches_nonneg i l
  have h₄ := matches_nonneg j k
  have h₅ := matches_nonneg j l
  have h₆ := matches_nonneg k l
  rcases le_or_gt 1 (collisions i j k l) with h | h
  · rw [← card_univ, ← nsmul_eq_mul, ← sum_const]
    apply sum_le_sum
    intro f _
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    refine (mul_le_mul (centered_bound G _ _) (centered_bound G _ _) (abs_nonneg _) zero_le_one).trans ?_
    simpa using h
  · unfold collisions at h
    have hz (x : Fin m) : matchesIndex x x = 1 := by simp [matchesIndex]
    have hzero : (∑ f : Fin m → V, centered G (f i) (f j) * centered G (f k) (f l)) = 0 := by
      apply disjoint_sum
      all_goals rintro rfl; simp only [hz] at h; linarith
    rw [hzero]
    exact mul_nonneg (Nat.cast_nonneg _) (by unfold collisions; linarith)

private lemma second_moment (m : ℕ) :
    (∑ f : Fin m → V, (∑ i, ∑ j, centered G (f i) (f j)) ^ 2) ≤
      (Fintype.card (Fin m → V) : ℝ) * (6 * (m : ℝ) ^ 3) := by
  have expand (f : Fin m → V) :
      (∑ i, ∑ j, centered G (f i) (f j)) ^ 2 =
        ∑ i, ∑ j, ∑ k, ∑ l, centered G (f i) (f j) * centered G (f k) (f l) := by
    rw [sq]
    simp only [sum_mul]
    simp only [mul_sum]
  simp_rw [expand]
  rw [← collision_total m]
  simp only [mul_sum]
  rw [sum_comm]
  apply sum_le_sum
  intro i _
  rw [sum_comm]
  apply sum_le_sum
  intro j _
  rw [sum_comm]
  apply sum_le_sum
  intro k _
  rw [sum_comm]
  exact sum_le_sum (fun l _ ↦ covariance_le G i j k l)

/-- Upper tail for the non-edge density of a uniform sample with replacement. -/
theorem sample_density_tail (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    ((univ.filter fun f : Fin m → V ↦ density G + ε < density (G.comap f)).card : ℝ) /
      (Fintype.card (Fin m → V) : ℝ) ≤ 6 / ((m : ℝ) * ε ^ 2) := by
  let T := univ.filter fun f : Fin m → V ↦ density G + ε < density (G.comap f)
  have h : (T.card : ℝ) * ((m : ℝ) ^ 2 * ε) ^ 2 ≤
      (Fintype.card (Fin m → V) : ℝ) * (6 * (m : ℝ) ^ 3) := by
    refine le_trans ?_ (second_moment G m)
    rw [← nsmul_eq_mul, ← sum_const]
    apply le_trans _ (sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun f _ _ ↦ sq_nonneg _))
    apply sum_le_sum
    intro f hf
    rw [centered_sample G hm f]
    have hg := (mem_filter.mp hf).2
    exact pow_le_pow_left₀ (by positivity)
      (mul_le_mul_of_nonneg_left (by linarith only [hg]) (sq_nonneg _)) _
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  apply (mul_le_mul_iff_right₀ (show 0 < (m : ℝ) ^ 3 by positivity)).mp
  change (m : ℝ) ^ 3 * ((T.card : ℝ) * ((m : ℝ) * ε ^ 2)) ≤ _
  linarith only [h]

end KiwiLean.P6a
