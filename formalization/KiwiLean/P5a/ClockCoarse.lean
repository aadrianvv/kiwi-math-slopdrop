module

public import KiwiLean.P5a.ClockDensity

/-!
# Deterministic coarse-level clock comparison

Apply the interval bound separately to the two children, then average
over parents. Each square root is controlled by the total parent density,
so the occupation bound applies uniformly across levels.
-/

@[expose] public section

namespace KiwiLean.P5a.ClockGrid

open Finset Real
open scoped BigOperators

/-- Both clocks are tested on the child's times. The spatial scale in
the right hand side is the width of the parent. -/
def CoarseComparison (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ) (n : ℕ)
    (r : ℤ) (d m : ℕ) (C L : ℝ) : Prop :=
  ∀ (p : ClockNode m) (b : Bool),
    let P := block r d p
    let B := block r d (clockChild p b)
    let I := times z n B
    |(∑ t ∈ I, blockClock K B (S t)) - (∑ t ∈ I, blockClock K P (S t))| ≤
      C * (√((width d m : ℝ) * (∑ t ∈ I, blockClock K P (S t)) * L) + (width d m : ℝ) * L)

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {n d m s : ℕ} {r : ℤ} {C L ρ : ℝ}

private theorem child_error (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hm : m < d) (he : CoarseComparison K S z n r d m C L) (p : ClockNode m) (b : Bool) :
    let P := block r d p
    let B := block r d (clockChild p b)
    let I := times z n B
    |(∑ t ∈ I, blockClock K B (S t)) - (∑ t ∈ I, blockClock K P (S t))| ≤
      width d m * (C * (√(density K S z n r d m p * L) + L)) := by
  let P := block r d p
  let B := block r d (clockChild p b)
  let I := times z n B
  have hsub : I ⊆ times z n P := by
    intro t ht
    exact mem_times.mpr ⟨(mem_times.mp ht).1, child_subset hm p b (mem_times.mp ht).2⟩
  have hw : 0 < (width d m : ℝ) := Nat.cast_pos.mpr (width_pos d m)
  have htotal : (∑ t ∈ I, blockClock K P (S t)) ≤ width d m * density K S z n r d m p := by
    rw [density_eq hm.le, mul_div_cancel₀ _ hw.ne']
    exact sum_le_sum_of_subset_of_nonneg hsub (fun _ _ _ => blockClock_nonneg hK _ _)
  have hroot : √((width d m : ℝ) * (∑ t ∈ I, blockClock K P (S t)) * L) ≤
      width d m * √(density K S z n r d m p * L) := by
    calc
      _ ≤ √((width d m : ℝ)^2 * (density K S z n r d m p * L)) := by
        apply sqrt_le_sqrt
        convert mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htotal hw.le) hL using 1
        ring
      _ = _ := by rw [sqrt_mul (sq_nonneg _), sqrt_sq hw.le]
  exact (he p b).trans (by
    linarith only [mul_le_mul_of_nonneg_left hroot hC])

/-- Parent-by-parent difference of densities. A single node uses its own
density in the square-root error term. -/
theorem coarse_node_step (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hm : m < d) (he : CoarseComparison K S z n r d m C L) (p : ClockNode m) :
    |childAverage (density K S z n r d (m + 1)) p - density K S z n r d m p| ≤
      2 * C * (√(density K S z n r d m p * L) + L) := by
  let P := block r d p
  let B (b : Bool) := block r d (clockChild p b)
  let error (b : Bool) := (∑ t ∈ times z n (B b), blockClock K (B b) (S t)) -
    (∑ t ∈ times z n (B b), blockClock K P (S t))
  have hw : 0 < (width d m : ℝ) := Nat.cast_pos.mpr (width_pos d m)
  have hid : (width d m : ℝ) *
      (childAverage (density K S z n r d (m + 1)) p - density K S z n r d m p) =
      error false + error true := by
    rw [mul_sub, density_eq hm.le, mul_div_cancel₀ _ hw.ne',
      times_split z n hm p, sum_union (times_children_disjoint z n r d p),
      childAverage, density_eq hm, density_eq hm, width_split hm, Nat.cast_mul, Nat.cast_ofNat]
    have hw' : 0 < (width d (m+1) : ℝ) := Nat.cast_pos.mpr (width_pos d (m+1))
    unfold error B P
    field_simp
    ring
  apply le_of_mul_le_mul_left _ hw
  rw [← abs_of_pos hw, ← abs_mul, hid, abs_of_pos hw]
  refine (abs_add_le _ _).trans ?_
  have hf : |error false| ≤ _ := child_error hK hC hL hm he p false
  have ht : |error true| ≤ _ := child_error hK hC hL hm he p true
  linarith only [hf, ht]

private theorem mean_sqrt_le {f : ClockNode m → ℝ} (hf : ∀ p, 0 ≤ f p) (hL : 0 ≤ L)
    (hρ : (𝔼 p, f p) ≤ ρ) : (𝔼 p, √(f p * L)) ≤ √(ρ * L) := by
  have h := expect_mul_sq_le_sq_mul_sq univ (fun p => √(f p * L)) (fun _ => (1 : ℝ))
  simp only [mul_one, one_pow, Fintype.expect_const, Real.sq_sqrt (mul_nonneg (hf _) hL)] at h
  apply Real.le_sqrt_of_sq_le
  rw [← expect_mul] at h
  exact h.trans (mul_le_mul_of_nonneg_right hρ hL)

/-- The level mean changes by at most twice the uniform error factor.
Cauchy–Schwarz is used only over the finite collection of parent nodes. -/
theorem coarse_level_step (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hz : IsSchedule r (2^d) z) (hρ : occupation K S n r (2^d) / (2 : ℝ)^d ≤ ρ)
    (hm : m < d) (he : CoarseComparison K S z n r d m C L) :
    |(𝔼 p, density K S z n r d (m + 1) p) - (𝔼 p, density K S z n r d m p)| ≤
      2 * C * (√(ρ * L) + L) := by
  rw [mean_children, ← expect_sub_distrib]
  refine (abs_expect_le _ _).trans ((expect_le_expect fun p _ =>
    coarse_node_step hK hC hL hm he p).trans ?_)
  rw [← mul_expect, expect_add_distrib, Fintype.expect_const]
  exact mul_le_mul_of_nonneg_left (add_le_add
    (mean_sqrt_le (density_nonneg hK m) hL ((density_mean_le hK hz m).trans hρ)) le_rfl)
    (by positivity)

theorem coarse_mean_step (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hz : IsSchedule r (2^d) z) (hρ : occupation K S n r (2^d) / (2 : ℝ)^d ≤ ρ)
    (hm : m < d) (he : CoarseComparison K S z n r d m C L) :
    |(𝔼 p, density K S z n r d (m + 1) p) - (𝔼 p, density K S z n r d m p)| ≤
      4 * C * (√(ρ * L) + L) :=
  (coarse_level_step hK hC hL hz hρ hm he).trans
    (mul_le_mul_of_nonneg_right (by linarith) (by positivity))

/-- Summing the level comparisons bounds motion in either direction. -/
theorem coarse_mean_change (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hz : IsSchedule r (2^d) z) (hρ : occupation K S n r (2^d) / (2 : ℝ)^d ≤ ρ)
    (hs : s ≤ d) (he : ∀ m < s, CoarseComparison K S z n r d m C L) :
    |(𝔼 p, density K S z n r d s p) - (𝔼 p, density K S z n r d 0 p)| ≤
      2 * C * (√(ρ * L) + L) * s := by
  induction s with
  | zero => simp
  | succ s ih =>
    refine (abs_sub_le _ (𝔼 p, density K S z n r d s p) _).trans ?_
    rw [Nat.cast_succ]
    have h₁ := ih (Nat.le_of_succ_le hs) (fun m hm => he m (Nat.lt_succ_of_lt hm))
    have h₂ := coarse_level_step hK hC hL hz hρ hs (he s (Nat.lt_succ_self s))
    linarith only [h₁, h₂]

/-- The start density at the fine scales is at most the root density
plus a deterministic allowance per coarse level. -/
theorem coarse_mean_bound (hK : ∀ x, 0 ≤ K x) (hC : 0 ≤ C) (hL : 0 ≤ L)
    (hz : IsSchedule r (2^d) z) (hρ : occupation K S n r (2^d) / (2 : ℝ)^d ≤ ρ)
    (hs : s ≤ d) (he : ∀ m < s, CoarseComparison K S z n r d m C L) :
    (𝔼 p, density K S z n r d s p) ≤ (𝔼 p, density K S z n r d 0 p) +
      4 * C * (√(ρ * L) + L) * s := by
  have h := (abs_le.mp (coarse_mean_change hK hC hL hz hρ hs he)).2
  linarith only [h, show 0 ≤ C * (√(ρ * L) + L) * s by positivity]

end KiwiLean.P5a.ClockGrid
