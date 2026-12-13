module

public import KiwiLean.P5a.MovingCanonical

/-! # The common-target bound on arbitrary sparse sets of parents

Mask the omitted parents by empty time sets. The global moving-grid
error is unchanged, and the imbalance and scale charges are incurred
only on the selected set. No enumeration of subsets is needed. -/

@[expose] public section
namespace KiwiLean.P5a.ClockGrid
open Finset MeasureTheory Real

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {Y : Ω → ℝ}
    {S : ℕ → ℝ} {z : ℕ → ℤ} {n m d : ℕ} {r : ℤ} {ρ B c : ℝ}

theorem LevelVariance.sparse_overlaps (h : LevelVariance μ Y S n r d m ρ B) (hz : Monotone z)
    (Q : Finset (ClockNode m)) (J : ClockNode m → Finset ℕ) (U V : ClockNode m → ℕ → ℝ)
    (e : ClockNode m → ℝ)
    (hj : ∀ p ∈ Q, J p ⊆ times z n (block r d p))
    (hmono : ∀ p, Monotone (U p))
    (hu : ∀ p t, U p t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)))
    (hv : ∀ p t, V p t ∈ Set.Icc (left r d p : ℝ) (left r d p + (width d m : ℝ)))
    (he : ∀ p ∈ Q, nodeMass (clock μ Y) S z n r d p *
      maxSeparation (J p) (width d m) (U p) (V p) ≤ e p) :
    ∑ p ∈ Q, targetVariance μ Y S (J p) (U p) (V p) ≤
      24 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * (width d m : ℝ) *
      (2 * ∑ p ∈ Q, e p + (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4)) := by
  classical
  let J' := fun p => if p ∈ Q then J p else ∅
  have hj' (p) : J' p ⊆ times z n (block r d p) := by
    by_cases hp : p ∈ Q
    · simpa only [J', ite_eq_left hp] using hj p hp
    · simp [J', hp]
  have he' (p) : nodeMass (clock μ Y) S z n r d p *
      maxSeparation (J' p) (width d m) (U p) (V p) ≤ if p ∈ Q then e p else 0 := by
    by_cases hp : p ∈ Q
    · simpa only [J', ite_eq_left hp] using he p hp
    · simp [J', hp, maxSeparation]
  have hv' (p) : targetVariance μ Y S (J' p) (U p) (V p) =
      if p ∈ Q then targetVariance μ Y S (J p) (U p) (V p) else 0 := by
    by_cases hp : p ∈ Q <;> simp [J', hp, targetVariance]
  have hh := h.overlaps hz J' U V (fun p => if p ∈ Q then e p else 0) hj' hmono hu hv he'
  simpa only [hv', sum_ite_mem, univ_inter] using hh

/-- Child overlap term of (5), with each parent paying only its own
clock spacing, split imbalance and subinterval errors. -/
theorem LevelVariance.sparse_adjacent (h : LevelVariance μ Y S n r d (m+1) ρ B)
    (hK : ∀ x, 0 ≤ clock μ Y x) (hc : 0 < c) (hC : ∀ x, clock μ Y x ≤ c/2)
    (hz : Monotone z) (hm : m+1 < d) (b : Bool) (Q : Finset (ClockNode (m+1)))
    (e : ClockNode (m+1) → ℝ) (he : ∀ p ∈ Q, SplitErrors (clock μ Y) S z n r d p (e p)) :
    let J := canonicalCuts (clock μ Y) S z n r d c
    let U := canonicalTarget (clock μ Y) S z n r d c
    let D := density (clock μ Y) S z n r d
    let w := (width d (m+1) : ℝ)
    ∑ p ∈ Q, targetVariance μ Y S (J (m+1) p ∩ J (m+2) (clockChild p b))
      (U (m+1) p) (U (m+2) (clockChild p b)) ≤
      24 * (1 + ∫ ω, Y ω ^ 2 ∂μ) * w *
      (2 * ∑ p ∈ Q, (6 * c * w + w / 2 * splitImbalance D p + 3 * e p) +
        (32 + 24 * B) * (2:ℝ)^d * (√ρ * log (2 * ρ)^4)) := by
  intro J U D w
  have hj := canonicalCuts_control hK hc hC hz S n r d
  exact h.sparse_overlaps hz Q (fun p => J (m+1) p ∩ J (m+2) (clockChild p b))
    (U (m+1)) (fun p => U (m+2) (clockChild p b))
    (fun p => 6 * c * w + w / 2 * splitImbalance D p + 3 * e p)
    (fun p _ => inter_subset_left.trans (hj.inside m (by omega) p))
    (canonicalTarget_mono hK hc hC S z n r d)
    (fun p t => canonicalTarget_bounds p t) (fun p t => child_target_bounds hm p b t)
    (fun p hp => (he p hp).adjacent_separation hK hc hC hz hm b)

end KiwiLean.P5a.ClockGrid
