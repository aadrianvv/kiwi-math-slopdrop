module

public import KiwiLean.P5a.ClockGrid

/-!
# Clock density on the spatial tree

At a given level the occupied times partition the horizon. Averaging over
nodes cancels the node width and leaves one division by the root width.
The leaves recover the schedule score, and the root uses only the spatial
mass of the kernel.
-/

@[expose] public section

namespace KiwiLean.P5a.ClockGrid

open Finset
open scoped BigOperators

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {n d m : ℕ} {r : ℤ} {M : ℝ}

/-- Both endpoint sums of a block obey the same mass bound. -/
theorem blockClock_upper (hM : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x - i)) ≤ M)
    (x : ℝ) (B : Finset ℤ) : blockClock K B x ≤ M / B.card := by
  have h := hM x (B.image (fun i => i + 1))
  rw [sum_image (by intro i _ j _ he; exact add_right_cancel he)] at h
  unfold blockClock cellClock
  rw [expect_eq_sum_div_card, ← sum_div, sum_add_distrib]
  exact div_le_div_of_nonneg_right (by linarith only [h, hM x B]) (by positivity)

theorem normalized_expect {w : ℕ} (hw : 2^m * w = 2^d) (f : ClockNode m → ℝ) :
    (𝔼 p, f p / w) = (∑ p, f p) / (2 : ℝ)^d := by
  rw [expect_eq_sum_div_card, card_univ, ← sum_div, div_div, mul_comm (w : ℝ)]
  congr 1
  have hc : Fintype.card (ClockNode m) = 2^m := by
    unfold ClockNode
    rw [Fintype.card_pi_const, Fintype.card_bool]
  rw [hc]
  exact_mod_cast hw

/-- Total clock in the assigned times, divided by the width of the node.
Levels deeper than the singleton leaves are padded by zeros. -/
noncomputable def density (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ) (n : ℕ)
    (r : ℤ) (d : ℕ) : ClockTree := fun m p =>
  if m ≤ d then
    (∑ t ∈ times z n (block r d p), blockClock K (block r d p) (S t)) / width d m
  else 0

theorem density_eq (hm : m ≤ d) (p : ClockNode m) :
    density K S z n r d m p =
      (∑ t ∈ times z n (block r d p), blockClock K (block r d p) (S t)) / width d m := by
  rw [density, ite_eq_left hm]

theorem density_nonneg (hK : ∀ x, 0 ≤ K x) (m : ℕ) (p : ClockNode m) :
    0 ≤ density K S z n r d m p := by
  unfold density
  split
  · exact div_nonneg (sum_nonneg fun _ _ => blockClock_nonneg hK _ _) (by positivity)
  · exact le_rfl

theorem density_level (hm : m ≤ d) :
    (𝔼 p, density K S z n r d m p) =
      (∑ p : ClockNode m, ∑ t ∈ times z n (block r d p),
        blockClock K (block r d p) (S t)) / (2 : ℝ)^d := by
  simp only [density_eq hm]
  exact normalized_expect (width_mul hm) _

private theorem level_disjoint (z : ℕ → ℤ) (n : ℕ) (hm : m ≤ d) :
    (↑(univ : Finset (ClockNode m)) : Set (ClockNode m)).PairwiseDisjoint
      (fun p => times z n (block r d p)) :=
  fun _ _ _ _ hpq => times_disjoint z n hm hpq

/-- Replacing spatial blocks by ordered representative cells gives a legal
schedule. In particular every level is bounded by the optimal score. -/
theorem density_mean_le (hK : ∀ x, 0 ≤ K x) (hz : IsSchedule r (2^d) z) (m : ℕ) :
    (𝔼 p, density K S z n r d m p) ≤ occupation K S n r (2^d) / (2 : ℝ)^d := by
  by_cases hm : m ≤ d
  · rw [density_level hm]
    apply div_le_div_of_nonneg_right _ (by positivity)
    refine ordered_blockClock_le_occupation hK S univ (fun p => times z n (block r d p))
      (block r d) (by positivity) (fun p _ => block_nonempty r d p)
      (fun p _ => block_subset hm p) (fun p _ => filter_subset _ _)
      (level_disjoint z n hm) ?_
    intro p _ q _ t ht v hv htv
    exact (times_ordered hz.1 hm ht hv htv).imp_left (congrArg (block r d))
  · simp only [density, ite_eq_right hm, Fintype.expect_const]
    exact div_nonneg (occupation_nonneg hK S n r (by positivity)) (by positivity)

/-- At maximum depth each occupied block is the singleton selected by the
schedule. Summing the disjoint time sets loses no mass. -/
theorem density_last (hz : IsSchedule r (2^d) z) :
    (𝔼 p, density K S z n r d d p) = scheduleScore K S n z / (2 : ℝ)^d := by
  rw [density_level le_rfl, scheduleScore]
  congr 1
  have hcov := times_cover (n := n) hz (le_refl d)
  rw [← hcov, sum_biUnion (level_disjoint z n le_rfl)]
  refine sum_congr rfl fun p _ => sum_congr rfl fun t ht => ?_
  have hz' : z t ∈ block r d p := (mem_filter.mp ht).2
  rw [block_leaf, mem_singleton] at hz'
  rw [block_leaf, blockClock, expect_singleton, hz']

/-- The spatial mass bound gives a sharper estimate at every coarse level. -/
theorem density_mean_mass (hM : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x - i)) ≤ M)
    (hz : IsSchedule r (2^d) z) (hm : m ≤ d) :
    (𝔼 p, density K S z n r d m p) ≤ (n : ℝ) * M / (width d m * (2 : ℝ)^d) := by
  rw [density_level hm, ← div_div]
  apply div_le_div_of_nonneg_right _ (by positivity)
  calc
    _ ≤ ∑ p : ClockNode m, ∑ _ ∈ times z n (block r d p), M / width d m := by
      refine sum_le_sum fun p _ => sum_le_sum fun t _ => ?_
      simpa only [card_block] using blockClock_upper hM (S t) (block r d p)
    _ = _ := by
      rw [← sum_biUnion (level_disjoint z n hm), times_cover hz hm, sum_const, card_range,
        nsmul_eq_mul, mul_div_assoc]

theorem density_root (hM : ∀ x : ℝ, ∀ B : Finset ℤ, (∑ i ∈ B, K (x - i)) ≤ M)
    (hz : IsSchedule r (2^d) z) :
    (𝔼 p, density K S z n r d 0 p) ≤ (n : ℝ) * M / ((2 : ℝ)^d)^2 := by
  simpa only [width_zero, Nat.cast_pow, Nat.cast_ofNat, sq] using
    density_mean_mass (S := S) (n := n) hM hz (Nat.zero_le d)

end KiwiLean.P5a.ClockGrid
