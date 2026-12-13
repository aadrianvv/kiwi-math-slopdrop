module

public import KiwiLean.P5a.ClockGrid

/-! Passing from integer clock estimates to trapezoidal block comparisons. -/
@[expose] public section
namespace KiwiLean.P5a.ClockGrid

open Real Finset
open scoped BigOperators

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {r u v : ℤ}
    {n d m i j : ℕ} {C L : ℝ} {A B : Finset ℤ}

/-- Simultaneous integer-target comparisons on all time intervals. -/
def IntervalComparison (K : ℝ → ℝ) (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (H : ℕ) (C L : ℝ) : Prop :=
  ∀ u v : ℤ, r ≤ u → u ≤ v → v ≤ r + H → ∀ i j : ℕ, i ≤ j → j ≤ n →
    |∑ t ∈ Ico i j, (K (S t - u) - K (S t - v))| ≤
      C * (√((∑ t ∈ Ico i j, ∑ x ∈ Icc u v, K (S t - x)) * L) + ((v : ℝ) - u + 1) * L)

/-- The full integer clock sum charges each endpoint at most twice as much
as the trapezoidal clock sum of the enclosing block. -/
theorem interval_clock_le (hK : ∀ x, 0 ≤ K x) (x : ℝ) (p : ClockNode m)
    (hu : left r d p ≤ u) (hv : v ≤ left r d p + width d m) :
    (∑ y ∈ Icc u v, K (x - y)) ≤ 2 * (width d m : ℝ) * blockClock K (block r d p) x := by
  let a := left r d p
  let b := a + (width d m : ℤ)
  have hw := width_pos d m
  have hsub : Icc u v ⊆ Ico a b ∪ Ico (a+1) (b+1) := by
    intro t ht
    simp only [mem_union, mem_Ico, b, a]
    obtain ⟨ht₁, ht₂⟩ := mem_Icc.mp ht
    omega
  have he : (Ico a b).card = width d m := card_block r d p
  have he' : block r d p = Ico a b := rfl
  rw [he', blockClock_trapezoid, he, mul_assoc,
    mul_div_cancel₀ _ (by positivity : (width d m : ℝ) ≠ 0), mul_div_cancel₀ _ (by norm_num)]
  refine (sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => hK _)).trans ?_
  rw [← sum_union_inter]
  exact le_add_of_nonneg_right (sum_nonneg fun _ _ => hK _)

private theorem expect_bound {f : ℤ → ℝ} (hA : A.Nonempty) (hB : B.Nonempty)
    (hab : ∀ a ∈ A, ∀ b ∈ B, f a - f b ≤ C) :
    (𝔼 a ∈ A, f a) - (𝔼 b ∈ B, f b) ≤ C := by
  rw [sub_le_iff_le_add]
  refine expect_le hA fun a ha => ?_
  rw [← sub_le_iff_le_add']
  exact le_expect hB fun b hb => by linarith only [hab a ha b hb]

/-- Average an integer-target oscillation estimate over all cells from
two nonempty subblocks. The subblocks need not be consecutive. -/
theorem subblock_oscillation (p : ClockNode m) (I : Finset ℕ)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : A ⊆ block r d p) (hb : B ⊆ block r d p)
    (h : ∀ u ∈ Icc (left r d p) (left r d p + width d m),
      ∀ v ∈ Icc (left r d p) (left r d p + width d m),
      |(∑ t ∈ I, K (S t - u)) - (∑ t ∈ I, K (S t - v))| ≤ C) :
    |(∑ t ∈ I, blockClock K A (S t)) - (∑ t ∈ I, blockClock K B (S t))| ≤ C := by
  have hc (a : ℤ) (ha' : a ∈ A) (b : ℤ) (hb' : b ∈ B) :
      |(∑ t ∈ I, cellClock K a (S t)) - (∑ t ∈ I, cellClock K b (S t))| ≤ C := by
    obtain ⟨ha₁, ha₂⟩ := mem_Ico.mp (ha ha')
    obtain ⟨hb₁, hb₂⟩ := mem_Ico.mp (hb hb')
    have h₁ := abs_le.mp (h a (mem_Icc.mpr ⟨ha₁,ha₂.le⟩) b (mem_Icc.mpr ⟨hb₁,hb₂.le⟩))
    have h₂ := abs_le.mp (h (a+1) (mem_Icc.mpr (by omega)) (b+1) (mem_Icc.mpr (by omega)))
    simp only [cellClock, ← sum_div, sum_add_distrib]
    exact abs_le.mpr ⟨by linarith only [h₁.1,h₂.1], by linarith only [h₁.2,h₂.2]⟩
  unfold blockClock
  rw [← expect_sum_comm, ← expect_sum_comm, abs_sub_le_iff]
  exact ⟨expect_bound hA hB (fun a ha b hb => (abs_sub_le_iff.mp (hc a ha b hb)).1),
    expect_bound hB hA (fun b hb a ha => (abs_sub_le_iff.mp (hc a ha b hb)).2)⟩

private theorem clock_radius_le {M w T y : ℝ} (hC : 0 ≤ C) (hL : 0 ≤ L) (hw : 0 ≤ w)
    (hM : 0 ≤ M) (ht : T ≤ 2 * w * M) (hy : y ≤ 2 * w) :
    C * (√(T * L) + y * L) ≤ 4 * C * (√(w * M * L) + w * L) := by
  have hs : √(T * L) ≤ 2 * √(w * M * L) := by
    apply Real.sqrt_le_iff.mpr
    refine ⟨by positivity, ?_⟩
    rw [mul_pow, Real.sq_sqrt (by positivity)]
    linarith only [mul_le_mul_of_nonneg_right ht hL, show 0 ≤ w * M * L by positivity]
  rw [mul_comm 4 C, mul_assoc]
  apply mul_le_mul_of_nonneg_left _ hC
  linarith only [hs, mul_le_mul_of_nonneg_right hy hL, Real.sqrt_nonneg (w * M * L),
    mul_nonneg hw hL]

/-- Both endpoints of each block stay within the closed spatial root. -/
theorem block_endpoints (hm : m ≤ d) (p : ClockNode m) :
    r ≤ left r d p ∧ left r d p + width d m ≤ r + (↑(2^d : ℕ) : ℤ) := by
  have hw := width_pos d m
  have hs := block_subset (r := r) hm p
  have hl := mem_Ico.mp (hs (show left r d p ∈ block r d p from mem_Ico.mpr (by omega)))
  have hr := mem_Ico.mp (hs (show left r d p + width d m - 1 ∈ block r d p from
    mem_Ico.mpr (by omega)))
  omega

theorem integer_clock_comparison (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hcomp : IntervalComparison K S n r (2^d) C L) (hm : m ≤ d) (p : ClockNode m)
    (hij : i ≤ j) (hjn : j ≤ n) (hu : left r d p ≤ u) (huv : u ≤ v)
    (hv : v ≤ left r d p + width d m) :
    |(∑ t ∈ Ico i j, K (S t - u)) - (∑ t ∈ Ico i j, K (S t - v))| ≤
      4 * C * (√((width d m : ℝ) * (∑ t ∈ Ico i j, blockClock K (block r d p) (S t)) * L)
        + (width d m : ℝ) * L) := by
  obtain ⟨hl, hr⟩ := block_endpoints (r := r) hm p
  rw [← sum_sub_distrib]
  refine (hcomp u v (hl.trans hu) huv (hv.trans hr) i j hij hjn).trans ?_
  apply clock_radius_le hC hL (by positivity) (sum_nonneg fun _ _ => blockClock_nonneg hK _ _)
  · rw [mul_sum]
    exact sum_le_sum fun _ _ => interval_clock_le hK _ p hu hv
  · have he : v - u + 1 ≤ 2 * (width d m : ℤ) := by have := width_pos d m; omega
    exact_mod_cast he

/-- Uniform comparison of any two nonempty collections of cells in
the same spatial block over the same time interval. -/
theorem subblock_clock_comparison (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hcomp : IntervalComparison K S n r (2^d) C L) (hm : m ≤ d) (p : ClockNode m)
    (hij : i ≤ j) (hjn : j ≤ n)
    (hA : A.Nonempty) (hB : B.Nonempty) (ha : A ⊆ block r d p) (hb : B ⊆ block r d p) :
    |(∑ t ∈ Ico i j, blockClock K A (S t)) - (∑ t ∈ Ico i j, blockClock K B (S t))| ≤
      4 * C * (√((width d m : ℝ) * (∑ t ∈ Ico i j, blockClock K (block r d p) (S t)) * L)
        + (width d m : ℝ) * L) := by
  refine subblock_oscillation p _ hA hB ha hb ?_
  intro u hu v hv
  obtain ⟨hu₁, hu₂⟩ := mem_Icc.mp hu
  obtain ⟨hv₁, hv₂⟩ := mem_Icc.mp hv
  rcases le_total u v with huv | hvu
  · exact integer_clock_comparison hK hC hL hcomp hm p hij hjn hu₁ huv hv₂
  · rw [abs_sub_comm]
    exact integer_clock_comparison hK hC hL hcomp hm p hij hjn hv₁ hvu hu₂

/-- In particular, the child-parent increment is controlled on the
schedule's actual interval of visits to that child. -/
theorem child_clock_comparison (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hcomp : IntervalComparison K S n r (2^d) C L) (hz : Monotone z)
    (hm : m < d) (p : ClockNode m) (b : Bool) :
    let I := times z n (block r d (clockChild p b))
    |(∑ t ∈ I, blockClock K (block r d (clockChild p b)) (S t)) -
      (∑ t ∈ I, blockClock K (block r d p) (S t))| ≤
      4 * C * (√((width d m : ℝ) * (∑ t ∈ I, blockClock K (block r d p) (S t)) * L)
        + (width d m : ℝ) * L) := by
  dsimp only
  obtain ⟨i, j, hij, hjn, he⟩ := times_ico hz n r d (clockChild p b)
  rw [he]
  exact subblock_clock_comparison hK hC hL hcomp hm.le p hij hjn
    (block_nonempty _ _ _) (block_nonempty _ _ _) (child_subset hm p b) (Subset.refl _)

end KiwiLean.P5a.ClockGrid
