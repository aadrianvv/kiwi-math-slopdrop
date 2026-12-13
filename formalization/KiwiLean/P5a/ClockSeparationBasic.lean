module

public import KiwiLean.P5a.ClockCorrectionFine

/-! # Comparing canonical targets in elapsed clock mass

Using a mass-weighted distance allows zero-mass blocks. The target
positions are evaluated only on the common retained times. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset

variable {I : Finset ℕ} {X Y : ℕ → ℝ} {b M E : ℝ} {t : ℕ}

/-- Maximum separation in block-width units, zero when there is no overlap. -/
noncomputable def maxSeparation (I : Finset ℕ) (b : ℝ) (X Y : ℕ → ℝ) : ℝ :=
  (insert 0 (I.image fun t => |X t - Y t| / b)).max' ⟨0, mem_insert_self _ _⟩

theorem maxSeparation_nonneg (I : Finset ℕ) (b : ℝ) (X Y : ℕ → ℝ) :
    0 ≤ maxSeparation I b X Y := le_max' _ _ (mem_insert_self _ _)

theorem maxSeparation_spec (hb : 0 < b) (ht : t ∈ I) :
    |X t - Y t| ≤ b * maxSeparation I b X Y := by
  rw [mul_comm, ← div_le_iff₀ hb]
  exact le_max' (insert 0 (I.image fun u => |X u - Y u| / b)) _
    (mem_insert_of_mem (mem_image_of_mem (fun u => |X u - Y u| / b) ht))

theorem maxSeparation_bound (hE : 0 ≤ E)
    (h : ∀ t ∈ I, M * (|X t - Y t| / b) ≤ E) :
    M * maxSeparation I b X Y ≤ E := by
  have hm : maxSeparation I b X Y ∈ insert 0 (I.image fun t => |X t - Y t| / b) :=
    max'_mem _ _
  rcases mem_insert.mp hm with he | he
  · rwa [he, mul_zero]
  obtain ⟨u, hu, h₁⟩ := mem_image.mp he
  rw [← h₁]
  exact h u hu

theorem maxSeparation_unit (hb : 0 < b) {l : ℝ}
    (hx : ∀ t ∈ I, X t ∈ Set.Icc l (l + b))
    (hy : ∀ t ∈ I, Y t ∈ Set.Icc l (l + b)) :
    maxSeparation I b X Y ∈ Set.Icc (0 : ℝ) 1 := by
  refine ⟨maxSeparation_nonneg _ _ _ _, ?_⟩
  rw [← one_mul (maxSeparation I b X Y)]
  refine maxSeparation_bound zero_le_one fun u hu => ?_
  rw [one_mul, div_le_one hb, abs_le]
  obtain ⟨h₁,h₂⟩ := hx u hu
  obtain ⟨h₃,h₄⟩ := hy u hu
  constructor <;> linarith

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {n d m : ℕ} {r : ℤ} {c c' : ℝ}

noncomputable def nodeClock (K : ℝ → ℝ) (S : ℕ → ℝ) (r : ℤ) (d : ℕ)
    (p : ClockNode m) (t : ℕ) : ℝ := blockClock K (block r d p) (S t)

noncomputable def nodeMass (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) : ℝ :=
  ∑ t ∈ times z n (block r d p), nodeClock K S r d p t

def startTime (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) : ℕ :=
  edgeTime z n (left r d p)

def endTime (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) : ℕ :=
  edgeTime z n (left r d p + width d m)

theorem startTime_le_endTime (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m) :
    startTime z n r d p ≤ endTime z n r d p :=
  edgeTime_mono z n (le_add_of_nonneg_right (by positivity))

theorem sum_times_mass (hz : Monotone z) (n : ℕ) (r : ℤ) (d : ℕ) (p : ClockNode m)
    (P : ℕ → ℝ) :
    (∑ t ∈ times z n (block r d p), P t) =
      ClockCut.mass P (endTime z n r d p) - ClockCut.mass P (startTime z n r d p) := by
  rw [times_edges hz]
  exact sum_Ico_eq_sub P (startTime_le_endTime z n r d p)

theorem nodeMass_density (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (hm : m ≤ d) (p : ClockNode m) :
    nodeMass K S z n r d p = width d m * density K S z n r d m p := by
  rw [density_eq hm, mul_div_cancel₀ _ (Nat.cast_pos.mpr (width_pos d m)).ne']
  rfl

theorem canonicalFraction_error (hK : ∀ x, 0 ≤ K x) (hc : 0 < c)
    (hC : ∀ x, K x ≤ c / 2) (hz : Monotone z) (q : ClockNode (m + 1))
    (ht : t ∈ canonicalCuts K S z n r d c (m+1) q) :
    let P := parentClock K S r d q
    let M := ∑ u ∈ times z n (block r d q), P u
    |M * canonicalFraction K S z n r d c (m+1) q t -
      (ClockCut.mass P t - ClockCut.mass P (startTime z n r d q))| ≤
      4 * (c * width d (m+1)) := by
  rw [canonicalCuts] at ht
  dsimp only
  rw [sum_times_mass hz, canonicalFraction]
  exact (parentClock_valid hK hc hC S r d q).fraction_error ht

/-- Two resolutions of the same node use the same reference clock, so no
density imbalance or comparison with another clock is needed. -/
theorem refinement_separation (hK : ∀ x, 0 ≤ K x)
    (hc : 0 < c) (hC : ∀ x, K x ≤ c / 2)
    (hc' : 0 < c') (hC' : ∀ x, K x ≤ c' / 2) (hz : Monotone z)
    (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (d : ℕ) (q : ClockNode (m+1)) :
    let w := (width d (m+1) : ℝ)
    let J := canonicalCuts K S z n r d c (m+1) q ∩ canonicalCuts K S z n r d c' (m+1) q
    let U := canonicalTarget K S z n r d c (m+1) q
    let V := canonicalTarget K S z n r d c' (m+1) q
    let M := ∑ t ∈ times z n (block r d q), parentClock K S r d q t
    M * maxSeparation J w U V ≤ 4 * (c + c') * w := by
  intro w J U V M
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos _ _)
  have hm : 0 ≤ M := sum_nonneg fun _ _ => blockClock_nonneg hK _ _
  refine maxSeparation_bound (by positivity) fun t ht => ?_
  obtain ⟨ht₁, ht₂⟩ := mem_inter.mp ht
  have h₁ := abs_le.mp (canonicalFraction_error hK hc hC hz q ht₁)
  have h₂ := abs_le.mp (canonicalFraction_error hK hc' hC' hz q ht₂)
  unfold U V canonicalTarget
  rw [add_sub_add_left_eq_sub, ← mul_sub, abs_mul, abs_of_pos hw,
    mul_div_cancel_left₀ _ hw.ne', ← abs_of_nonneg hm, ← abs_mul, abs_le]
  unfold M w
  constructor <;> linarith only [h₁, h₂]

/-- In the node's own clock the mass is at most twice the parent-clock mass. -/
theorem refinement_node_separation (hK : ∀ x, 0 ≤ K x)
    (hc' : 0 < c') (hC' : ∀ x, K x ≤ c' / 2) (hcc : c' ≤ c) (hz : Monotone z)
    (S : ℕ → ℝ) (n : ℕ) (r : ℤ) (hm : m < d) (q : ClockNode (m+1)) :
    let w := (width d (m+1) : ℝ)
    let J := canonicalCuts K S z n r d c (m+1) q ∩ canonicalCuts K S z n r d c' (m+1) q
    let U := canonicalTarget K S z n r d c (m+1) q
    let V := canonicalTarget K S z n r d c' (m+1) q
    nodeMass K S z n r d q * maxSeparation J w U V ≤ 16 * c * w := by
  intro w J U V
  have hh := refinement_separation hK (hc'.trans_le hcc)
    (fun x => (hC' x).trans (by linarith)) hc' hC' hz S n r d q
  have h₁ : nodeMass K S z n r d q ≤
      2 * ∑ t ∈ times z n (block r d q), parentClock K S r d q t := by
    rw [mul_sum]
    exact sum_le_sum fun _ _ => parent_blockClock_le hK _ hm q
  apply le_trans (mul_le_mul_of_nonneg_right h₁ (maxSeparation_nonneg J w U V))
  unfold J U V w
  dsimp only at hh
  linarith only [hh, mul_le_mul_of_nonneg_right hcc (Nat.cast_nonneg (α := ℝ) (width d (m+1)))]

end KiwiLean.P5a.ClockGrid
