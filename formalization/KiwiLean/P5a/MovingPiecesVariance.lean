module

public import KiwiLean.P5a.MovingPieces
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

/-!
# Variance on the time pieces of a moving target

At the outer right endpoint of the parent, interpolation does not use the
next integer clock. We first localize the short-distance estimate to the
closed block, then sum the resulting bounds over the consecutive pieces.
-/

@[expose] public section

namespace KiwiLean.P5a.MovingPieces

open MeasureTheory Finset

noncomputable section

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {X : Ω → ℝ} {x z S : ℝ} {l r : ℤ}

private theorem close_right_endpoint (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ X u) (S : ℝ)
    (hlr : l < r) (hx : x ≤ (r : ℝ)) (hd : |x - r| ≤ 1) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S r (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * |x - r| ^ 2 * ∑ u ∈ Icc l r, clock μ X (S - u) := by
  have hx' : x ∈ Set.Icc ((r-1 : ℤ) : ℝ) (((r-1 : ℤ) : ℝ) + 1) := by
    rw [Int.cast_sub, Int.cast_one, sub_add_cancel]
    exact ⟨by linarith [(abs_le.mp hd).1], hx⟩
  have he (F : ℤ → ℝ) : interpolate F x - interpolate F r =
      (r - x : ℝ) * (interpolate F (r-1 : ℤ) - interpolate F r) := by
    rw [interpolate_on_cell F hx', interpolate_intCast, interpolate_intCast, sub_add_cancel,
      Int.cast_sub, Int.cast_one]
    ring
  have h := integral_interpolatedNoise_sub_sq_le hX hμ hpos S
    (show ((r-1 : ℤ) : ℝ) ∈ Set.Icc (l : ℝ) r from
      ⟨Int.cast_le.mpr (by omega), Int.cast_le.mpr (by omega)⟩)
    (show (r : ℝ) ∈ Set.Icc (l : ℝ) r from ⟨Int.cast_le.mpr hlr.le, le_rfl⟩)
  have hω (ω) : (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S r (X ω)) ^ 2 =
      (r - x : ℝ)^2 * (interpolatedNoise μ X S (r-1 : ℤ) (X ω) -
        interpolatedNoise μ X S r (X ω)) ^ 2 := by
    unfold interpolatedNoise
    rw [he, mul_pow]
  simp_rw [hω]
  rw [integral_const_mul, sq_abs, sub_sq_comm x]
  exact (mul_le_mul_of_nonneg_left h (sq_nonneg _)).trans_eq (by ring)

private theorem close_inside_ordered (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ X u) (S : ℝ)
    (hlr : l < r) (hx : (l : ℝ) ≤ x) (hz : z ≤ (r : ℝ)) (hxz : x ≤ z)
    (hd : |x - z| ≤ 1) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S z (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * |x - z| ^ 2 * ∑ u ∈ Icc l r, clock μ X (S - u) := by
  rcases hz.eq_or_lt with rfl | hz
  · exact close_right_endpoint hX hμ hpos S hlr hxz hd
  apply (integral_interpolatedNoise_sub_sq_le_of_close hX hμ hpos S hd).trans
  have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  rw [min_eq_left hxz, max_eq_right hxz]
  apply sum_le_sum_of_subset_of_nonneg
  · intro u hu
    have hh := Int.le_floor.mpr hx
    have hh' := Int.floor_lt.mpr hz
    simp only [mem_Icc] at hu ⊢
    omega
  · exact fun _ _ _ => clock_nonneg (hX.integrable (by norm_num)) hμ _

/-- Even at an integer right endpoint, the short-distance bound charges
only the clocks in the closed block. -/
theorem close_inside (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ u : ℝ, |u| ≤ 2 → 1 ≤ clock μ X u) (S : ℝ)
    (hlr : l < r) (hx : x ∈ Set.Icc (l : ℝ) r) (hz : z ∈ Set.Icc (l : ℝ) r)
    (hd : |x - z| ≤ 1) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S z (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * |x - z| ^ 2 * ∑ u ∈ Icc l r, clock μ X (S - u) := by
  rcases le_total x z with h | h
  · exact close_inside_ordered hX hμ hpos S hlr hx.1 hz.2 h hd
  · rw [abs_sub_comm] at hd ⊢
    simp_rw [sub_sq_comm (interpolatedNoise μ X S x _)]
    exact close_inside_ordered hX hμ hpos S hlr hz.1 hx.2 h hd

/-- At unit width the short-distance estimate improves the coefficient. -/
def factor (w : ℕ) (η : ℝ) := if w = 1 then min 1 (η ^ 2) else 1

theorem factor_nonneg (w : ℕ) (η : ℝ) : 0 ≤ factor w η := by
  unfold factor
  split <;> positivity

variable {a : ℤ} {w q i j u : ℕ} {η : ℝ}

/-- The single-step bound on a piece, including the unit-width improvement. -/
theorem pointwise_variance (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ v : ℝ, |v| ≤ 2 → 1 ≤ clock μ X v) (S : ℝ)
    (hw : 0 < w) (hu : u < q)
    (hx : x ∈ Set.Icc (lower a w u : ℝ) (upper a w q u))
    (hz : z ∈ Set.Icc (lower a w u : ℝ) (upper a w q u))
    (hd : |x - z| ≤ η) (hη : η ≤ w) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S z (X ω)) ^ 2 ∂μ) ≤
      24 * (1 + ∫ ω, X ω ^ 2 ∂μ) * w * factor w η *
        blockClock (clock μ X) (enlarged a w q u) S := by
  have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  have hK := clock_nonneg (hX.integrable (by norm_num)) hμ
  have hc := enlarged_clock_sum_le hK S a hw hu
  let C := 4 * (1 + ∫ ω, X ω ^ 2 ∂μ)
  have hC : 0 ≤ C := by unfold C; positivity
  refine le_trans (b := C * factor w η * ∑ k ∈ Icc (lower a w u) (upper a w q u),
    clock μ X (S - k)) ?_ ?_
  · by_cases he : w = 1
    · have hη' : η ≤ 1 := by simpa [he] using hη
      have hs : η ^ 2 ≤ 1 := by nlinarith [(abs_nonneg (x-z)).trans hd]
      rw [factor, ite_eq_left he, min_eq_right hs]
      have hl := enlarged_width a w hu
      apply (close_inside hX hμ hpos S (show lower a w u < upper a w q u by omega)
        hx hz (hd.trans hη')).trans
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hd _) hC)
        (sum_nonneg fun _ _ => hK _)
    · rw [factor, ite_eq_right he, mul_one]
      exact integral_interpolatedNoise_sub_sq_le hX hμ hpos S hx hz
  · refine (mul_le_mul_of_nonneg_left hc (mul_nonneg hC (factor_nonneg w η))).trans_eq ?_
    unfold C
    ring

/-- Sum of the enlarged clocks, with each subblock used only on its own
time piece. -/
def enlargedMass (K : ℝ → ℝ) (R : ℕ → ℝ) (a : ℤ) (w q i j : ℕ) (U : ℕ → ℝ) :=
  ∑ r ∈ range q, ∑ t ∈ piece a w q i j U r, blockClock K (enlarged a w q r) (R t)

/-- The variance function is evaluated at the realized position and targets
for each time. No conditioning on the realized targets is used. -/
def varianceSum (μ : Measure Ω) (X : Ω → ℝ) (R U V : ℕ → ℝ) (i j : ℕ) :=
  ∑ t ∈ Ico i j, ∫ ω, (interpolatedNoise μ X (R t) (U t) (X ω) -
    interpolatedNoise μ X (R t) (V t) (X ω)) ^ 2 ∂μ

variable {U V : ℕ → ℝ}

/-- A parent of width `q*w` split into `q` consecutive pieces. The second
target may be arbitrary within the stipulated separation. -/
theorem variance_sum_le (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ v : ℝ, |v| ≤ 2 → 1 ≤ clock μ X v) (R : ℕ → ℝ)
    (hij : i ≤ j) (hq : 0 < q) (hw : 0 < w) (hmono : MonotoneOn U (Set.Ico i j))
    (hU : ∀ t ∈ Ico i j, U t ∈ Set.Icc (a : ℝ) (edge a w q))
    (hV : ∀ t ∈ Ico i j, V t ∈ Set.Icc (a : ℝ) (edge a w q))
    (hd : ∀ t ∈ Ico i j, |U t - V t| ≤ η) (hη : η ≤ w) :
    varianceSum μ X R U V i j ≤
      24 * (1 + ∫ ω, X ω ^ 2 ∂μ) * w * factor w η *
        enlargedMass (clock μ X) R a w q i j U := by
  unfold varianceSum enlargedMass
  rw [← sum_pieces hij hq (fun t ht => (hU t ht).1) w, mul_sum]
  apply sum_le_sum
  intro u hu
  rw [mul_sum]
  apply sum_le_sum
  intro t ht
  have hsep := hd t (piece_subset _ _ _ hij _ _ ht)
  obtain ⟨hx, hz⟩ := targets_in_enlarged hij hmono hU hV (mem_range.mp hu) ht (hsep.trans hη)
  exact pointwise_variance hX hμ hpos _ hw (mem_range.mp hu) hx hz hsep hη

/-- When the width is `2^m` and there are `2^k` pieces, the resulting
factor agrees with the coefficient in the grouped summation theorem. -/
theorem dyadic_factor {m k : ℕ} (hk : k ≤ m) (d : ℝ) :
    (2 : ℝ)^(m-k) * factor (2^(m-k)) ((2 : ℝ)^m * d) =
      (2 : ℝ)^m * MovingVariance.coefficient m k d := by
  have he : (2 : ℕ)^(m-k) = 1 ↔ k = m := by
    constructor
    · intro h
      by_contra hne
      have ht := pow_lt_pow_right₀ (show (1 : ℕ) < 2 by decide) (show 0 < m-k by omega)
      rw [pow_zero, h] at ht
      exact lt_irrefl _ ht
    · rintro rfl; simp
  simp only [factor, he]
  rw [MovingVariance.coefficient, ← mul_div_assoc, eq_div_iff (by positivity),
    mul_right_comm, ← pow_add, Nat.sub_add_cancel hk]

/-- The variance hypothesis for (2), at a dyadic scale with `2^k d ≤ 1`.
The hypotheses on `k` and `d` follow from `MovingVariance.level_le` and
`MovingVariance.level_spec` for the maximal subdivision. -/
theorem variance_sum_dyadic (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ v : ℝ, |v| ≤ 2 → 1 ≤ clock μ X v) (R : ℕ → ℝ)
    (hij : i ≤ j) {m k : ℕ} (hk : k ≤ m) {d : ℝ} (hkd : (2 : ℝ)^k * d ≤ 1)
    (hmono : MonotoneOn U (Set.Ico i j))
    (hU : ∀ t ∈ Ico i j, U t ∈ Set.Icc (a : ℝ) (a + (2 : ℝ)^m))
    (hV : ∀ t ∈ Ico i j, V t ∈ Set.Icc (a : ℝ) (a + (2 : ℝ)^m))
    (hd : ∀ t ∈ Ico i j, |U t - V t| ≤ (2 : ℝ)^m * d) :
    varianceSum μ X R U V i j ≤
      24 * (1 + ∫ ω, X ω ^ 2 ∂μ) * (2 : ℝ)^m * MovingVariance.coefficient m k d *
        enlargedMass (clock μ X) R a (2^(m-k)) (2^k) i j U := by
  have he : (edge a (2^(m-k)) (2^k) : ℝ) = a + (2 : ℝ)^m := by
    unfold edge
    push_cast
    rw [← pow_add, Nat.add_sub_of_le hk]
  rw [← he] at hU hV
  have hη : (2 : ℝ)^m * d ≤ ((2^(m-k) : ℕ) : ℝ) := by
    push_cast
    have h := mul_le_mul_of_nonneg_left hkd (show 0 ≤ (2 : ℝ)^(m-k) by positivity)
    rwa [← mul_assoc, ← pow_add, Nat.sub_add_cancel hk, mul_one] at h
  refine (variance_sum_le hX hμ hpos R hij (by positivity) (by positivity) hmono hU hV hd hη).trans_eq ?_
  rw [mul_assoc (24 * _), Nat.cast_pow, Nat.cast_ofNat, dyadic_factor hk, ← mul_assoc]

open MovingVariance

/-- Original block clock on a time interval. -/
def parentMass (K : ℝ → ℝ) (R : ℕ → ℝ) (a : ℤ) (m i j : ℕ) :=
  ∑ t ∈ Ico i j, blockClock K (Ico a (a + 2^m)) (R t)

/-- Moving-target estimate (2) on a finite set of labels, assuming the
ordered-clock budget and comparison (1) on the grouped enlarged clocks.
The interval and target data are deterministic and may be evaluated on a
realized path. -/
theorem grouped_variance {ι : Type*} {s : Finset ι} {m : ℕ} {ρ H C : ℝ}
    (hX : MemLp X 2 μ) (hμ : ∫ ω, X ω ∂μ = 0)
    (hpos : ∀ v : ℝ, |v| ≤ 2 → 1 ≤ clock μ X v) (R : ℕ → ℝ)
    (hρ : 1 ≤ ρ) (hH : 0 ≤ H) (hC : 0 ≤ C)
    (A : ι → ℤ) (I J : ι → ℕ) (D : ι → ℝ) (U V : ι → ℕ → ℝ)
    (hI : ∀ p ∈ s, I p ≤ J p) (hD : ∀ p ∈ s, D p ∈ Set.Icc (0 : ℝ) 1)
    (hmono : ∀ p ∈ s, MonotoneOn (U p) (Set.Ico (I p) (J p)))
    (hU : ∀ p ∈ s, ∀ t ∈ Ico (I p) (J p), U p t ∈ Set.Icc (A p : ℝ) (A p + (2 : ℝ)^m))
    (hV : ∀ p ∈ s, ∀ t ∈ Ico (I p) (J p), V p t ∈ Set.Icc (A p : ℝ) (A p + (2 : ℝ)^m))
    (hd : ∀ p ∈ s, ∀ t ∈ Ico (I p) (J p), |U p t - V p t| ≤ (2 : ℝ)^m * D p) :
    let P := fun p => parentMass (clock μ X) R (A p) m (I p) (J p)
    let k := fun p => level m ρ (D p)
    let E := fun p => enlargedMass (clock μ X) R (A p) (2^(m-k p)) (2^(k p)) (I p) (J p) (U p)
    (∑ p ∈ s, P p) ≤ H * ρ → GroupedComparison s m ρ H C D E P →
    ∑ p ∈ s, varianceSum μ X R (U p) (V p) (I p) (J p) ≤
      24 * (1 + ∫ ω, X ω ^ 2 ∂μ) * (2 : ℝ)^m *
      (2 * ∑ p ∈ s, D p * P p + (32 + 24 * C) * H * (Real.sqrt ρ * Real.log (2 * ρ)^4)) := by
  intro P k E hm hc
  have hnn : 0 ≤ ∫ ω, X ω ^ 2 ∂μ := integral_nonneg fun _ => sq_nonneg _
  refine moving_variance hρ hH hC (by positivity) hD ?_ hm ?_ hc
  · intro p _
    exact sum_nonneg fun _ _ => blockClock_nonneg
      (clock_nonneg (hX.integrable (by norm_num)) hμ) _ _
  · intro p hp
    exact variance_sum_dyadic hX hμ hpos R (hI p hp) (level_le _ _ _)
      (level_spec m hρ (hD p hp).2).2 (hmono p hp) (hU p hp) (hV p hp) (hd p hp)

end
end KiwiLean.P5a.MovingPieces
