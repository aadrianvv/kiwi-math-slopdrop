module

public import KiwiLean.P5a.ClockVariance
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-!
# Linearly interpolated targets

Each target in an integer block gives a convex combination of the
integer targets in that block. Two nearby targets differ by a weighted
sum of at most two unit increments. The weights sum to their distance.
-/

@[expose] public section

namespace KiwiLean.P5a

open Finset MeasureTheory

noncomputable section

/-- The affine interpolation of integer data on each unit cell. -/
def interpolate (F : ℤ → ℝ) (x : ℝ) : ℝ :=
  (1 - (x - ⌊x⌋)) * F ⌊x⌋ + (x - ⌊x⌋) * F (⌊x⌋ + 1)

@[simp] theorem interpolate_intCast (F : ℤ → ℝ) (i : ℤ) : interpolate F i = F i := by
  simp [interpolate]

theorem interpolate_on_cell (F : ℤ → ℝ) {i : ℤ} {x : ℝ} (hx : x ∈ Set.Icc (i : ℝ) (i+1)) :
    interpolate F x = (1 - (x - i)) * F i + (x - i) * F (i+1) := by
  rcases hx.2.eq_or_lt with h | h
  · have hc : (i : ℝ) + 1 = ↑(i+1 : ℤ) := by push_cast; rfl
    rw [h, hc, interpolate_intCast, ← hc]
    ring
  · unfold interpolate
    rw [Int.floor_eq_iff.mpr ⟨hx.1, h⟩]

/-- Adjacent pieces agree at their common integer endpoint. -/
theorem continuous_interpolate (F : ℤ → ℝ) : Continuous (interpolate F) := by
  have h (i : ℤ) : ContinuousOn (interpolate F) (Set.Icc (i : ℝ) (i+1)) := by
    have hc : Continuous (fun x : ℝ => (1 - (x - i)) * F i + (x - i) * F (i+1)) :=
      ((continuous_const.sub (continuous_id.sub continuous_const)).mul continuous_const).add
        ((continuous_id.sub continuous_const).mul continuous_const)
    exact hc.continuousOn.congr fun _ hx => interpolate_on_cell F hx
  apply continuous_iff_continuousAt.mpr
  intro x
  have hu := (h (⌊x⌋ - 1)).union_of_isClosed (h ⌊x⌋) isClosed_Icc isClosed_Icc
  rw [Int.cast_sub, Int.cast_one, sub_add_cancel, Set.Icc_union_Icc_eq_Icc
    (by linarith) (by linarith)] at hu
  exact hu.continuousAt (Icc_mem_nhds (by linarith [Int.floor_le x]) (Int.lt_floor_add_one x))

/-- Convex weights inside the specified block. At the right endpoint the
second weight vanishes, so no value outside the block is needed. -/
theorem interpolate_weights {a b : ℤ} {x : ℝ} (hx : x ∈ Set.Icc (a : ℝ) b) :
    ∃ p : ℤ → ℝ, (∀ i ∈ Icc a b, 0 ≤ p i) ∧ (∑ i ∈ Icc a b, p i) = 1 ∧
      ∀ F : ℤ → ℝ, interpolate F x = ∑ i ∈ Icc a b, p i * F i := by
  have h₀ : ⌊x⌋ ∈ Icc a b := mem_Icc.mpr
    ⟨Int.le_floor.mpr hx.1, Int.cast_le.mp ((Int.floor_le x).trans hx.2)⟩
  rcases hx.2.eq_or_lt with he | he
  · subst x
    have hb : b ∈ Icc a b := by simpa only [Int.floor_intCast] using h₀
    refine ⟨fun i => if b = i then 1 else 0, fun i _ => by dsimp only; split <;> simp, ?_, ?_⟩
    · exact sum_ite_eq_of_mem _ _ (fun _ => 1) hb
    · intro F
      simp only [interpolate_intCast, ite_mul, one_mul, zero_mul, sum_ite_eq, ite_eq_left hb]
  have h₁ : ⌊x⌋ + 1 ∈ Icc a b := by
    have hl := (mem_Icc.mp h₀).1
    have hu := Int.floor_lt.mpr he
    exact mem_Icc.mpr (by omega)
  let r := x - ⌊x⌋
  have hr : 0 ≤ r := sub_nonneg.mpr (Int.floor_le x)
  have hr' : 0 ≤ 1 - r := by unfold r; linarith [Int.lt_floor_add_one x]
  refine ⟨fun i => (if ⌊x⌋ = i then 1 - r else 0) + (if ⌊x⌋+1 = i then r else 0), ?_, ?_, ?_⟩
  · intro i _
    exact add_nonneg (by split <;> first | assumption | exact le_rfl)
      (by split <;> first | assumption | exact le_rfl)
  · rw [sum_add_distrib, sum_ite_eq_of_mem _ _ _ h₀, sum_ite_eq_of_mem _ _ _ h₁]
    ring
  · intro F
    simp only [add_mul, ite_mul, zero_mul, sum_add_distrib, sum_ite_eq, ite_eq_left h₀,
      ite_eq_left h₁]
    rfl

/-- On a segment of length at most one, only the first and last unit
increments can contribute to the change in the interpolant. -/
theorem interpolate_sub_of_close {x z : ℝ} (hxz : x ≤ z) (hd : z ≤ x + 1) :
    ∃ u v : ℝ, 0 ≤ u ∧ 0 ≤ v ∧ u + v = z - x ∧
      ∀ F : ℤ → ℝ, interpolate F x - interpolate F z =
        u * (F ⌊x⌋ - F (⌊x⌋+1)) + v * (F ⌊z⌋ - F (⌊z⌋+1)) := by
  have h₁ := Int.floor_mono hxz
  have h₂ := Int.floor_mono hd
  rw [Int.floor_add_one] at h₂
  rcases eq_or_ne ⌊z⌋ ⌊x⌋ with he | he
  · refine ⟨z - x, 0, sub_nonneg.mpr hxz, le_rfl, add_zero _, fun F => ?_⟩
    unfold interpolate
    rw [he]
    ring
  have hj : ⌊z⌋ = ⌊x⌋ + 1 := by omega
  refine ⟨⌊x⌋ + 1 - x, z - ⌊z⌋, sub_nonneg.mpr (Int.lt_floor_add_one x).le,
    sub_nonneg.mpr (Int.floor_le z), ?_, fun F => ?_⟩
  · rw [hj, Int.cast_add, Int.cast_one]
    ring
  · unfold interpolate
    rw [hj, Int.cast_add, Int.cast_one]
    ring

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {X : Ω → ℝ}

/-- One-step centered gain interpolated in the target coordinate. -/
def interpolatedNoise (μ : Measure Ω) (X : Ω → ℝ) (S x y : ℝ) : ℝ :=
  interpolate (fun i => clockNoise μ X (S - i) y) x

theorem continuous_interpolatedNoise (μ : Measure Ω) (X : Ω → ℝ) (S y : ℝ) :
    Continuous (fun x => interpolatedNoise μ X S x y) := continuous_interpolate _

variable [IsProbabilityMeasure μ]

theorem memLp_interpolatedNoise (hX : MemLp X 2 μ) (S x : ℝ) :
    MemLp (fun ω => interpolatedNoise μ X S x (X ω)) 2 μ :=
  ((memLp_clockNoise hX _).const_mul _).add ((memLp_clockNoise hX _).const_mul _)

theorem integral_interpolatedNoise (hX : MemLp X 2 μ) (S x : ℝ) :
    (∫ ω, interpolatedNoise μ X S x (X ω) ∂μ) = 0 := by
  have hi (i : ℤ) := (memLp_clockNoise hX (S - i)).integrable (by norm_num)
  unfold interpolatedNoise interpolate
  rw [integral_add ((hi _).const_mul _) ((hi _).const_mul _),
    integral_const_mul, integral_const_mul, integral_clockNoise (hX.integrable (by norm_num)),
    integral_clockNoise (hX.integrable (by norm_num)), mul_zero, mul_zero, add_zero]

/-- The common-block estimate retains the constant of the integer-target bound. -/
theorem integral_interpolatedNoise_sub_sq_le (hX : MemLp X 2 μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hpos : ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ X z)
    (S : ℝ) {a b : ℤ} {x z : ℝ} (hx : x ∈ Set.Icc (a : ℝ) b) (hz : z ∈ Set.Icc (a : ℝ) b) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S z (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * ∑ i ∈ Icc a b, clock μ X (S - i) := by
  obtain ⟨p, hp, hp', he⟩ := interpolate_weights hx
  obtain ⟨q, hq, hq', he'⟩ := interpolate_weights hz
  simp_rw [interpolatedNoise, he, he']
  exact integral_weighted_clockNoise_sub_sq_le hX hμ hpos S hp hp' hq hq'

omit [IsProbabilityMeasure μ] in
private theorem two_increment_sq_le {Y Z : Ω → ℝ} (hY : MemLp Y 2 μ) (hZ : MemLp Z 2 μ)
    {u v C : ℝ} (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hy : (∫ ω, Y ω ^ 2 ∂μ) ≤ C) (hz : (∫ ω, Z ω ^ 2 ∂μ) ≤ C) :
    (∫ ω, (u * Y ω + v * Z ω) ^ 2 ∂μ) ≤ (u+v) ^ 2 * C := by
  have hi : Integrable (fun ω => (u * Y ω + v * Z ω) ^ 2) μ :=
    ((hY.const_mul u).add (hZ.const_mul v)).integrable_sq
  have h₁ := hY.integrable_sq.const_mul ((u+v) * u)
  have h₂ := hZ.integrable_sq.const_mul ((u+v) * v)
  refine (integral_mono hi (h₁.add h₂) ?_).trans ?_
  · intro ω
    simp only [Pi.add_apply]
    linarith only [mul_nonneg (mul_nonneg hu hv) (sq_nonneg (Y ω - Z ω))]
  · simp only [Pi.add_apply]
    rw [integral_add h₁ h₂, integral_const_mul, integral_const_mul]
    linarith only [mul_le_mul_of_nonneg_left hy (mul_nonneg (add_nonneg hu hv) hu),
      mul_le_mul_of_nonneg_left hz (mul_nonneg (add_nonneg hu hv) hv)]

private theorem close_ordered (hX : MemLp X 2 μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hpos : ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ X z)
    (S : ℝ) {x z : ℝ} (hxz : x ≤ z) (hd : z ≤ x + 1) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S z (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * |x - z| ^ 2 *
        ∑ i ∈ Icc ⌊x⌋ (⌊z⌋+1), clock μ X (S - i) := by
  let Y (i : ℤ) (ω : Ω) :=
    clockNoise μ X (S - i) (X ω) - clockNoise μ X (S - ↑(i+1 : ℤ)) (X ω)
  have hY (i : ℤ) : MemLp (Y i) 2 μ := (memLp_clockNoise hX _).sub (memLp_clockNoise hX _)
  let C := 4 * (1 + ∫ ω, X ω ^ 2 ∂μ)
  have hC : 0 ≤ C := by
    have hnn : 0 ≤ (∫ ω, X ω ^ 2 ∂μ) := integral_nonneg fun _ => sq_nonneg _
    unfold C
    positivity
  have hi (i : ℤ) (hl : ⌊x⌋ ≤ i) (hr : i ≤ ⌊z⌋) :
      (∫ ω, Y i ω ^ 2 ∂μ) ≤ C * ∑ j ∈ Icc ⌊x⌋ (⌊z⌋+1), clock μ X (S - j) := by
    apply (integral_clockNoise_sub_sq_le hX hμ hpos S (show i ≤ i+1 by omega)).trans
    apply mul_le_mul_of_nonneg_left _ hC
    apply sum_le_sum_of_subset_of_nonneg
    · intro j hj
      simp only [mem_Icc] at hj ⊢
      omega
    · exact fun _ _ _ => clock_nonneg (hX.integrable (by norm_num)) hμ _
  obtain ⟨u, v, hu, hv, he, hsub⟩ := interpolate_sub_of_close hxz hd
  have h := two_increment_sq_le (hY ⌊x⌋) (hY ⌊z⌋) hu hv
    (hi _ le_rfl (Int.floor_mono hxz)) (hi _ (Int.floor_mono hxz) le_rfl)
  simp_rw [interpolatedNoise, hsub]
  rw [he] at h
  refine h.trans_eq ?_
  rw [sq_abs, sub_sq_comm]
  unfold C
  ring

/-- Nearby targets gain the square of their separation in the variance
bound, including when their segment crosses an integer. -/
theorem integral_interpolatedNoise_sub_sq_le_of_close (hX : MemLp X 2 μ)
    (hμ : ∫ ω, X ω ∂μ = 0) (hpos : ∀ z : ℝ, |z| ≤ 2 → 1 ≤ clock μ X z)
    (S : ℝ) {x z : ℝ} (hd : |x - z| ≤ 1) :
    (∫ ω, (interpolatedNoise μ X S x (X ω) - interpolatedNoise μ X S z (X ω)) ^ 2 ∂μ) ≤
      4 * (1 + ∫ ω, X ω ^ 2 ∂μ) * |x - z| ^ 2 *
        ∑ i ∈ Icc ⌊min x z⌋ (⌊max x z⌋ + 1), clock μ X (S - i) := by
  rcases le_total x z with hx | hz
  · rw [min_eq_left hx, max_eq_right hx]
    exact close_ordered hX hμ hpos S hx (by linarith [(abs_le.mp hd).1])
  · rw [min_eq_right hz, max_eq_left hz, abs_sub_comm]
    simp_rw [sub_sq_comm (interpolatedNoise μ X S x _)]
    exact close_ordered hX hμ hpos S hz (by linarith [(abs_le.mp hd).2])

/-- A monotone sequence remains monotone on interpolation. -/
theorem monotone_interpolate {F : ℤ → ℝ} (h : Monotone F) : Monotone (interpolate F) := by
  intro x z hxz
  have hf := Int.floor_mono hxz
  have hstep (i : ℤ) := sub_nonneg.mpr (h (show i ≤ i+1 by omega))
  unfold interpolate
  rcases hf.eq_or_lt with he | he
  · rw [he]
    linarith only [mul_nonneg (sub_nonneg.mpr hxz) (hstep ⌊z⌋)]
  · have hm := h (show ⌊x⌋ + 1 ≤ ⌊z⌋ by omega)
    have hu : 0 ≤ 1 - (x - ⌊x⌋) := by linarith [Int.lt_floor_add_one x]
    linarith only [hm, mul_nonneg hu (hstep ⌊x⌋),
      mul_nonneg (sub_nonneg.mpr (Int.floor_le z)) (hstep ⌊z⌋)]

/-- A common integer Lipschitz bound holds on the whole real line. -/
theorem abs_interpolate_sub_le {F : ℤ → ℝ} {C : ℝ}
    (h : ∀ i j : ℤ, |F i - F j| ≤ C * |(i : ℝ) - j|) (x z : ℝ) :
    |interpolate F x - interpolate F z| ≤ C * |x - z| := by
  have hp : Monotone (fun i : ℤ => C * i + F i) := by
    intro i j hij
    have hj := h i j
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.cast_le.mpr hij : (i : ℝ) ≤ j))] at hj
    linarith [(abs_le.mp hj).2]
  have hm : Monotone (fun i : ℤ => C * i - F i) := by
    intro i j hij
    have hj := h i j
    rw [abs_of_nonpos (sub_nonpos.mpr (Int.cast_le.mpr hij : (i : ℝ) ≤ j))] at hj
    linarith [(abs_le.mp hj).1]
  have hs (x z : ℝ) (hxz : x ≤ z) :
      |interpolate F x - interpolate F z| ≤ C * |x - z| := by
    have hl := monotone_interpolate hp hxz
    have hu := monotone_interpolate hm hxz
    rw [abs_of_nonpos (sub_nonpos.mpr hxz), abs_le]
    simp only [interpolate, Int.cast_add, Int.cast_one] at hl hu ⊢
    constructor <;> linarith only [hl, hu]
  rcases le_total x z with he | he
  · exact hs _ _ he
  · rw [abs_sub_comm, abs_sub_comm x]; exact hs _ _ he

theorem abs_interpolatedNoise_sub_le (hX : Integrable X μ) (S x z y : ℝ) :
    |interpolatedNoise μ X S x y - interpolatedNoise μ X S z y| ≤ 4 * |x - z| := by
  apply abs_interpolate_sub_le
  intro i j
  have h := abs_clockNoise_sub_le hX (S - i) (S - j) y
  rw [show S - i - (S - j) = (j : ℝ) - i by ring, abs_sub_comm (j : ℝ)] at h
  exact h

end
end KiwiLean.P5a
