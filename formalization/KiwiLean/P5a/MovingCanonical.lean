module

public import KiwiLean.P5a.MovingLevels
public import KiwiLean.P5a.ClockSeparationLoss

/-! # Variance of the common parts of the canonical cuts

On omitted times set the second target equal to the first one. This
masks all omitted increments without breaking monotonicity of the first
target or taking a union bound over the choices of common times. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset MeasureTheory Real MovingPieces

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {S : ℕ → ℝ} {z : ℕ → ℤ} {n m d : ℕ} {r : ℤ} {ρ B c c' : ℝ}

noncomputable def targetVariance (μ : Measure Ω) (Y : Ω → ℝ) (S : ℕ → ℝ)
    (J : Finset ℕ) (U V : ℕ → ℝ) : ℝ :=
  ∑ t ∈ J, ∫ ω, (interpolatedNoise μ Y (S t) (U t) (Y ω) -
    interpolatedNoise μ Y (S t) (V t) (Y ω)) ^ 2 ∂μ

private theorem targetVariance_mask {J : Finset ℕ} {i j : ℕ} (hj : J ⊆ Ico i j)
    (U V : ℕ → ℝ) :
    targetVariance μ Y S J U V =
      varianceSum μ Y S U (fun t => if t ∈ J then V t else U t) i j := by
  let W := fun t => if t ∈ J then V t else U t
  refine Eq.trans (b := targetVariance μ Y S J U W) ?_ ?_
  · apply sum_congr rfl
    intro t ht
    simp only [W, ite_eq_left ht]
  · unfold targetVariance varianceSum
    apply sum_subset hj
    intro t _ ht
    simp [W, ht]

/-- Supply a separate mass-weighted separation budget for each node.
The retained sets may be arbitrary subsets of the scheduled intervals. -/
theorem LevelVariance.overlaps (h : LevelVariance μ Y S n r d m ρ B) (hz : Monotone z)
    (J : ClockNode m → Finset ℕ) (U V : ClockNode m → ℕ → ℝ)
    (e : ClockNode m → ℝ)
    (hj : ∀ p, J p ⊆ times z n (block r d p))
    (hmono : ∀ p, Monotone (U p))
    (hu : ∀ p t, U p t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)))
    (hv : ∀ p t, V p t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)))
    (he : ∀ p, nodeMass (clock μ Y) S z n r d p *
      maxSeparation (J p) (width d m) (U p) (V p) ≤ e p) :
    ∑ p, targetVariance μ Y S (J p) (U p) (V p) ≤
      24 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * (width d m : ℝ) *
      (2 * ∑ p, e p + (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4)) := by
  let D := fun p => maxSeparation (J p) (width d m) (U p) (V p)
  let W := fun p t => if t ∈ J p then V p t else U p t
  have hw : 0 < (width d m : ℝ) := Nat.cast_pos.mpr (width_pos _ _)
  have hd (p) : D p ∈ Set.Icc (0:ℝ) 1 :=
    maxSeparation_unit hw (fun t _ => hu p t) (fun t _ => hv p t)
  have h₁ := h z hz D U W hd hmono (fun p t _ => hu p t)
    (fun p t _ => by
      unfold W
      split
      · exact hv p t
      · exact hu p t)
    (fun p t _ => by
      by_cases ht : t ∈ J p
      · simp only [W, ite_eq_left ht]
        exact maxSeparation_spec hw ht
      · simp only [W, ite_eq_right ht, sub_self, abs_zero]
        exact mul_nonneg hw.le (hd p).1)
  have h₂ (p : ClockNode m) :
      targetVariance μ Y S (J p) (U p) (V p) =
      varianceSum μ Y S (U p) (W p) (startTime z n r d p) (endTime z n r d p) := by
    refine targetVariance_mask ?_ _ _
    simpa only [times_edges hz, startTime, endTime] using hj p
  simp_rw [h₂]
  refine h₁.trans (mul_le_mul_of_nonneg_left (add_le_add_left
    (mul_le_mul_of_nonneg_left (sum_le_sum ?_) (by norm_num : (0:ℝ) ≤ 2)) _) ?_)
  · intro p _
    rw [mul_comm]
    exact he p
  · have hY : 0 ≤ ∫ ω, Y ω ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    positivity

/-- Two resolutions at the same node: the separation term is bounded
solely by the coarser clock spacing, including on zero-mass nodes. -/
theorem LevelVariance.refinement (h : LevelVariance μ Y S n r d (m+1) ρ B)
    (hK : ∀ x, 0 ≤ clock μ Y x) (hc' : 0 < c') (hC' : ∀ x, clock μ Y x ≤ c'/2)
    (hcc : c' ≤ c) (hz : Monotone z) (hm : m < d) :
    let J := canonicalCuts (clock μ Y) S z n r d
    let U := canonicalTarget (clock μ Y) S z n r d
    ∑ p, targetVariance μ Y S (J c (m+1) p ∩ J c' (m+1) p)
      (U c (m+1) p) (U c' (m+1) p) ≤
      24 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * (width d (m+1) : ℝ) *
      (32 * c * (2:ℝ)^d + (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4)) := by
  intro J U
  have hc := hc'.trans_le hcc
  have hC (x) := (hC' x).trans (div_le_div_of_nonneg_right hcc (by norm_num : (0:ℝ) ≤ 2))
  have hj := canonicalCuts_control hK hc hC hz S n r d
  have hsum : 2 * (∑ _p : ClockNode (m+1), 16 * c * (width d (m+1) : ℝ)) =
      32 * c * (2:ℝ)^d := by
    have hcard : Fintype.card (ClockNode (m+1)) = 2^(m+1) := by
      unfold ClockNode
      rw [Fintype.card_pi_const, Fintype.card_bool]
    have hw : (2:ℝ)^(m+1) * width d (m+1) = (2:ℝ)^d := by exact_mod_cast width_mul hm
    rw [sum_const, card_univ, hcard, nsmul_eq_mul, Nat.cast_pow, Nat.cast_ofNat, ← hw]
    ring
  rw [← hsum]
  exact h.overlaps hz (fun p => J c (m+1) p ∩ J c' (m+1) p)
    (U c (m+1)) (U c' (m+1)) (fun _ => 16 * c * (width d (m+1) : ℝ))
    (fun p => inter_subset_left.trans (hj.inside m hm p))
    (canonicalTarget_mono hK hc hC S z n r d)
    (fun p t => canonicalTarget_bounds p t) (fun p t => canonicalTarget_bounds p t)
    (refinement_node_separation hK hc' hC' hcc hz S n r hm)

/-- On either child overlap the additional charges are exactly the
split imbalance and the clock comparison errors. -/
theorem LevelVariance.adjacent (h : LevelVariance μ Y S n r d (m+1) ρ B)
    (hK : ∀ x, 0 ≤ clock μ Y x) (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hz : Monotone z) (hm : m+1 < d) (b : Bool) (e : ClockNode (m+1) → ℝ)
    (he : ∀ p, SplitErrors (clock μ Y) S z n r d p (e p)) :
    let J := canonicalCuts (clock μ Y) S z n r d c
    let U := canonicalTarget (clock μ Y) S z n r d c
    let D := density (clock μ Y) S z n r d
    let w := (width d (m+1) : ℝ)
    ∑ p, targetVariance μ Y S (J (m+1) p ∩ J (m+2) (clockChild p b))
      (U (m+1) p) (U (m+2) (clockChild p b)) ≤
      24 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * w *
      (2 * ∑ p : ClockNode (m+1), (6 * c * w + w / 2 * splitImbalance D p + 3 * e p) +
        (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4)) := by
  intro J U D w
  have hj := canonicalCuts_control hK hc hC hz S n r d
  exact h.overlaps hz (fun p => J (m+1) p ∩ J (m+2) (clockChild p b))
    (U (m+1)) (fun p => U (m+2) (clockChild p b))
    (fun p => 6 * c * w + w / 2 * splitImbalance D p + 3 * e p)
    (fun p => inter_subset_left.trans (hj.inside m (by omega) p))
    (canonicalTarget_mono hK hc hC S z n r d)
    (fun p t => canonicalTarget_bounds p t) (fun p t => child_target_bounds hm p b t)
    (fun p => (he p).adjacent_separation hK hc hC hz hm b)

end KiwiLean.P5a.ClockGrid
