module

public import KiwiLean.P5a.ClockSeparationBasic

/-! # Parent and child targets at a common precision

The two targets use different clocks. They are compared in units of
elapsed parent mass, and the child's half-width and spatial offset are
both taken into account. The parameter c includes the precision multiplier. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset

/-- Largest change of density at a binary split. -/
noncomputable def splitImbalance (D : ClockTree) {m : ℕ} (p : ClockNode m) : ℝ :=
  max |D (m+1) (clockChild p false) - D m p| |D (m+1) (clockChild p true) - D m p|

/-- Errors entering the comparison: the parent and grandparent clocks
on any subinterval, and each child and parent clock on the child's times. -/
structure SplitErrors (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ)
    (n : ℕ) (r : ℤ) (d : ℕ) {m : ℕ} (p : ClockNode (m+1)) (e : ℝ) : Prop where
  parent : ∀ i j, Ico i j ⊆ times z n (block r d p) →
    |(∑ t ∈ Ico i j, nodeClock K S r d p t) -
      (∑ t ∈ Ico i j, parentClock K S r d p t)| ≤ e
  child : ∀ b, |nodeMass K S z n r d (clockChild p b) -
    (∑ t ∈ times z n (block r d (clockChild p b)), nodeClock K S r d p t)| ≤ e

variable {K : ℝ → ℝ} {S : ℕ → ℝ} {z : ℕ → ℤ} {n d m t : ℕ} {r : ℤ} {c e : ℝ}
    {p : ClockNode (m+1)}

theorem splitImbalance_le (D : ClockTree) {l : ℕ} (q : ClockNode l) (b : Bool) :
    |D (l+1) (clockChild q b) - D l q| ≤ splitImbalance D q := by
  cases b
  · exact le_max_left _ _
  · exact le_max_right _ _

namespace SplitErrors
variable (h : SplitErrors K S z n r d p e)
include h

theorem nonneg : 0 ≤ e := (abs_nonneg _).trans (h.child false)

theorem parent_mass (hz : Monotone z) :
    |nodeMass K S z n r d p - (∑ i ∈ times z n (block r d p), parentClock K S r d p i)| ≤ e := by
  unfold nodeMass
  rw [times_edges hz]
  apply h.parent
  rw [times_edges hz]

theorem half_mass (hm : m + 1 < d) (b : Bool) :
    |nodeMass K S z n r d p / 2 -
      (∑ t ∈ times z n (block r d (clockChild p b)), nodeClock K S r d p t)| ≤
      (width d (m+2) : ℝ) * splitImbalance (density K S z n r d) p + e := by
  apply le_trans (abs_sub_le _ (nodeMass K S z n r d (clockChild p b)) _)
  apply add_le_add _ (h.child b)
  rw [nodeMass_density K S z n r hm.le, nodeMass_density K S z n r hm,
    width_split hm, Nat.cast_mul, Nat.cast_ofNat, abs_sub_comm]
  have h₁ := mul_le_mul_of_nonneg_left (splitImbalance_le (density K S z n r d) p b)
    (Nat.cast_nonneg (α := ℝ) (width d (m+2)))
  rw [← abs_of_nonneg (Nat.cast_nonneg (α := ℝ) (width d (m+2))), ← abs_mul] at h₁
  convert h₁ using 2
  · ring
  · rw [abs_of_nonneg (Nat.cast_nonneg _)]

/-- The parent target tracks elapsed mass of its own clock though its
marks are defined by the clock of its parent. -/
theorem parent_fraction (hK : ∀ x, 0 ≤ K x) (hc : 0 < c)
    (hC : ∀ x, K x ≤ c / 2) (hz : Monotone z)
    (ht : t ∈ canonicalCuts K S z n r d c (m+1) p) :
    let P := nodeClock K S r d p
    |nodeMass K S z n r d p * canonicalFraction K S z n r d c (m+1) p t -
      (ClockCut.mass P t - ClockCut.mass P (startTime z n r d p))| ≤
      4 * (c * width d (m+1)) + 2 * e := by
  intro P
  rw [canonicalCuts] at ht
  have ht' : t ∈ Ico (startTime z n r d p) (endTime z n r d p) :=
    ClockCut.cut_subset _ _ _ _ ht
  obtain ⟨h₁, h₂⟩ := mem_Ico.mp ht'
  have he := h.parent_mass hz
  rw [sum_times_mass hz] at he
  have hsub : Ico (startTime z n r d p) t ⊆ times z n (block r d p) := by
    rw [times_edges hz]
    exact Ico_subset_Ico le_rfl h₂.le
  have he' := h.parent _ _ hsub
  rw [sum_Ico_eq_sub _ h₁, sum_Ico_eq_sub _ h₁] at he'
  rw [canonicalFraction]
  apply le_trans ((parentClock_valid hK hc hC S r d p).reference_error ht _ _)
  rw [two_mul, ← add_assoc]
  exact add_le_add (add_le_add le_rfl he) he'

end SplitErrors

/-- Position of a child target in fractions of its parent's width. -/
noncomputable def halfFraction (b : Bool) (f : ℝ) : ℝ := ((if b then 1 else 0) + f) / 2

/-- One endpoint of the child's time interval coincides with the corresponding
parent endpoint. In the right child we measure the distance from the end. -/
private theorem halfFraction_error (b : Bool) {M N x y f A B : ℝ}
    (hM : |M / 2 - N| ≤ A) (hf : |N * f - y| ≤ B) (hf₀ : 0 ≤ f) (hf₁ : f ≤ 1)
    (hxy : if b then M - x = N - y else x = y) :
    |M * halfFraction b f - x| ≤ A + B := by
  cases b
  · have h := mul_le_mul hM hf₁ hf₀ ((abs_nonneg _).trans hM)
    rw [← abs_of_nonneg hf₀, ← abs_mul, mul_one] at h
    simp only [halfFraction, Bool.false_eq_true, ↓reduceIte] at hxy ⊢
    rw [abs_le] at h hf ⊢
    constructor <;> linarith only [h, hf, hxy]
  · have h := mul_le_mul hM (sub_le_self (1 : ℝ) hf₀) (sub_nonneg.mpr hf₁)
      ((abs_nonneg _).trans hM)
    rw [← abs_of_nonneg (sub_nonneg.mpr hf₁), ← abs_mul, mul_one] at h
    simp only [halfFraction, ↓reduceIte] at hxy ⊢
    rw [abs_le] at h hf ⊢
    constructor <;> linarith only [h, hf, hxy]

theorem endTime_right (z : ℕ → ℤ) (n : ℕ) (r : ℤ) {l : ℕ}
    (hm : l < d) (q : ClockNode l) :
    endTime z n r d (clockChild q true) = endTime z n r d q := by
  rw [endTime, endTime, left_true, width_split hm]
  congr 1
  omega

theorem SplitErrors.child_fraction (h : SplitErrors K S z n r d p e)
    (hK : ∀ x, 0 ≤ K x) (hc : 0 < c) (hC : ∀ x, K x ≤ c / 2)
    (hz : Monotone z) (hm : m + 1 < d) (b : Bool)
    (ht : t ∈ canonicalCuts K S z n r d c (m+2) (clockChild p b)) :
    let P := nodeClock K S r d p
    let f := canonicalFraction K S z n r d c (m+2) (clockChild p b) t
    |nodeMass K S z n r d p * halfFraction b f -
      (ClockCut.mass P t - ClockCut.mass P (startTime z n r d p))| ≤
      (width d (m+2) : ℝ) * splitImbalance (density K S z n r d) p + e +
        4 * (c * width d (m+2)) := by
  intro P f
  have hf : 0 ≤ f ∧ f ≤ 1 := ClockCut.fraction_bounds _ _ _ _ _
  have h₁ := canonicalFraction_error hK hc hC hz (clockChild p b) ht
  have hP : parentClock K S r d (clockChild p b) = P := by
    funext i
    rw [parentClock, clockParent_child]
    rfl
  dsimp only at h₁
  rw [hP] at h₁
  refine halfFraction_error b (h.half_mass hm b) h₁ hf.1 hf.2 ?_
  cases b
  · simp [startTime]
  · simp only [↓reduceIte, nodeMass, sum_times_mass hz, endTime_right z n r hm]
    unfold P
    ring

theorem target_distance_eq {l : ℕ} (hm : l < d) (q : ClockNode l)
    (b : Bool) (K : ℝ → ℝ) (S : ℕ → ℝ) (z : ℕ → ℤ) (n : ℕ) (r : ℤ) (c : ℝ) (t : ℕ) :
    let U := canonicalTarget K S z n r d c
    let F := canonicalFraction K S z n r d c
    |U l q t - U (l+1) (clockChild q b) t| / width d l =
      |F l q t - halfFraction b (F (l+1) (clockChild q b) t)| := by
  intro U F
  have he : U l q t - U (l+1) (clockChild q b) t =
      (width d l : ℝ) * (F l q t - halfFraction b (F (l+1) (clockChild q b) t)) := by
    unfold U F canonicalTarget halfFraction
    cases b <;> simp only [left_false, left_true, Bool.false_eq_true, ↓reduceIte,
      Int.cast_add, Int.cast_natCast, width_split hm, Nat.cast_mul, Nat.cast_ofNat] <;> ring
  have hw : 0 < (width d l : ℝ) := Nat.cast_pos.mpr (width_pos d l)
  rw [he, abs_mul, abs_of_pos hw, mul_div_cancel_left₀ _ hw.ne']

/-- The parent mass multiplied by the maximum separation, measured in
parent-width units, is bounded by the cut scale, the density imbalance
and the subinterval comparison errors. This is the estimate used on each
of the two child overlaps in the first line of (5). -/
theorem SplitErrors.adjacent_separation (h : SplitErrors K S z n r d p e)
    (hK : ∀ x, 0 ≤ K x) (hc : 0 < c) (hC : ∀ x, K x ≤ c / 2)
    (hz : Monotone z) (hm : m + 1 < d) (b : Bool) :
    let w := (width d (m+1) : ℝ)
    let J := canonicalCuts K S z n r d c
    let U := canonicalTarget K S z n r d c
    let Δ := splitImbalance (density K S z n r d) p
    nodeMass K S z n r d p * maxSeparation
      (J (m+1) p ∩ J (m+2) (clockChild p b)) w (U (m+1) p) (U (m+2) (clockChild p b)) ≤
      6 * c * w + w / 2 * Δ + 3 * e := by
  intro w J U Δ
  have hΔ : 0 ≤ Δ := (abs_nonneg _).trans (splitImbalance_le _ p false)
  have he := h.nonneg
  have hw : 0 < w := Nat.cast_pos.mpr (width_pos _ _)
  have hM : 0 ≤ nodeMass K S z n r d p :=
    sum_nonneg fun _ _ => blockClock_nonneg hK _ _
  refine maxSeparation_bound (by positivity) fun t ht => ?_
  obtain ⟨ht₁, ht₂⟩ := mem_inter.mp ht
  have h₁ := abs_le.mp (h.parent_fraction hK hc hC hz ht₁)
  have h₂ := abs_le.mp (h.child_fraction hK hc hC hz hm b ht₂)
  unfold U w Δ
  rw [target_distance_eq hm p b, ← abs_of_nonneg hM, ← abs_mul, abs_le]
  rw [width_split hm, Nat.cast_mul, Nat.cast_ofNat] at h₁ ⊢
  constructor <;> linarith only [h₁, h₂]

end KiwiLean.P5a.ClockGrid
