import KiwiLean.R411.LowOrderSpline
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.FieldSimp

/-! # From integer Bernstein controls to the true spline on the half-line

The integer controls of the nine low-order witnesses in R411 bound *every*
real argument, not just values sampled on a grid.
-/

namespace KiwiLean.R411.Spline

open Finset
open scoped BigOperators

private def weight (n j : ℕ) (t : ℝ) : ℝ := t^j * (1-t)^(n-j) * n.choose j

private theorem sum_weight (n : ℕ) (t : ℝ) :
    ∑ j ∈ range (n+1), weight n j t = 1 := by
  simp only [weight, ← add_pow, add_sub_cancel, one_pow]

private theorem weighted_power (a b t : ℝ) (n : ℕ) :
    ((1-t)*a+t*b)^n = ∑ j ∈ range (n+1), weight n j t * (a^(n-j)*b^j) := by
  rw [add_comm, add_pow (t*b) ((1-t)*a)]
  apply sum_congr rfl
  intro j _
  simp only [mul_pow, weight]
  ring

private noncomputable def inside (u w : ℤ) (t : ℝ) : ℝ := (1-t)*(u:ℝ) + t*(w:ℝ)

private theorem inside_bounds {u w : ℤ} (huw : u ≤ w) {t : ℝ} (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (u:ℝ) ≤ inside u w t ∧ inside u w t ≤ (w:ℝ) := by
  have hw : (u:ℝ) ≤ w := by exact_mod_cast huw
  unfold inside
  constructor
  · nlinarith only [mul_nonneg ht₀ (sub_nonneg.mpr hw)]
  · nlinarith only [mul_nonneg (sub_nonneg.mpr ht₁) (sub_nonneg.mpr hw)]

private theorem single_interp (n : ℕ) (hn : 0 < n) (y u w : ℤ) (huw : u ≤ w)
    (hy : 32*y ≤ u ∨ w ≤ 32*y) (t : ℝ) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    (max (((32*y : ℤ) : ℝ) - inside u w t) 0)^n =
      ∑ j ∈ range (n+1), weight n j t * (singleControl n j u w y : ℝ) := by
  have ⟨hl,hh⟩ := inside_bounds huw ht₀ ht₁
  by_cases h : w ≤ 32*y
  · have h' : (w:ℝ) ≤ ((32*y:ℤ):ℝ) := by exact_mod_cast h
    rw [max_eq_left (by linarith)]
    have heq : (((32*y:ℤ):ℝ) - inside u w t) =
       (1-t)*((32*y-u:ℤ):ℝ)+t*((32*y-w:ℤ):ℝ) := by
      unfold inside; push_cast; ring
    rw [heq, weighted_power]
    simp only [singleControl, h, ↓reduceIte, Int.cast_mul, Int.cast_pow]
  · have h' : (((32*y:ℤ):ℝ)) ≤ u := by exact_mod_cast hy.resolve_right h
    rw [max_eq_right (by linarith : ((32*y:ℤ):ℝ) - inside u w t ≤ 0), zero_pow hn.ne']
    simp [singleControl, h]

private def separated (u w y : ℤ) : Prop := 32*y ≤ u ∨ w ≤ 32*y
private instance (u w y : ℤ) : Decidable (separated u w y) := by unfold separated; infer_instance

private theorem geometry : ∀ (s : Fin 9) (c : Fin 3) (i : Fin 32),
    (grid s c i).1 < (grid s c i).2 ∧
    separated (grid s c i).1 (grid s c i).2 (knots s).1 ∧
    separated (grid s c i).1 (grid s c i).2 (knots s).2.1 ∧
    separated (grid s c i).1 (grid s c i).2 (knots s).2.2 := by decide +kernel

/-- R411 section 7's witness evaluated in the integer grid parameter
`x = 32·10⁶·y`. Its three knots are at `32*a,32*b,32*c`. -/
noncomputable def scaledSpline (s : Fin 9) (x : ℝ) : ℝ :=
  let n := order s
  (2:ℝ)^(n-1) *
    (2*(max (((32*(knots s).1:ℤ):ℝ)-x) 0)^n -
     2*(max (((32*(knots s).2.1:ℤ):ℝ)-x) 0)^n +
       (max (((32*(knots s).2.2:ℤ):ℝ)-x) 0)^n) / (scale:ℝ)^n

private noncomputable def normControl (s : Fin 9) (c : Fin 3) (i : Fin 32) (j : ℕ) : ℝ :=
  (2:ℝ)^(order s-1)*(control s c i j : ℝ)/(scale:ℝ)^(order s)

private lemma norm_bounds (s : Fin 9) (c : Fin 3) (i : Fin 32) {j : ℕ} (hj : j ≤ order s) :
    -(1/32:ℝ) ≤ normControl s c i j ∧ normControl s c i j ≤ 9/5 := by
  have ⟨hl,hu⟩ := controls_bound s c i hj
  have hl' : -((scale:ℝ)^order s) ≤ 32*((2:ℝ)^(order s-1)*(control s c i j:ℝ)) := by
    exact_mod_cast hl
  have hu' : 5*((2:ℝ)^(order s-1)*(control s c i j:ℝ)) ≤ 9*((scale:ℝ)^order s) := by
    exact_mod_cast hu
  have hp : 0 < (scale:ℝ)^(order s) := by norm_num [scale]
  unfold normControl
  constructor
  · apply (le_div_iff₀ hp).2
    linarith only [hl']
  · apply (div_le_iff₀ hp).2
    linarith only [hu']

private theorem interpolate (s : Fin 9) (c : Fin 3) (i : Fin 32) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    scaledSpline s (inside (grid s c i).1 (grid s c i).2 t) =
      ∑ j ∈ range (order s+1), weight (order s) j t * normControl s c i j := by
  obtain ⟨huw,ha,hb,hc⟩ := geometry s c i
  have hn : 0 < order s := by unfold order; omega
  simp only [scaledSpline]
  rw [single_interp _ hn _ _ _ huw.le ha t ht₀ ht₁,
    single_interp _ hn _ _ _ huw.le hb t ht₀ ht₁,
    single_interp _ hn _ _ _ huw.le hc t ht₀ ht₁]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold normControl
  rcases hg : grid s c i with ⟨u,w⟩
  rcases hk : knots s with ⟨a,b,d⟩
  simp only [control, hk, hg, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  ring

private theorem cell_bounds (s : Fin 9) (c : Fin 3) (i : Fin 32) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    -(1/32:ℝ) ≤ scaledSpline s (inside (grid s c i).1 (grid s c i).2 t) ∧
    scaledSpline s (inside (grid s c i).1 (grid s c i).2 t) ≤ 9/5 := by
  rw [interpolate s c i t ht₀ ht₁]
  have hw j : 0 ≤ weight (order s) j t := by
    unfold weight
    have := sub_nonneg.mpr ht₁
    positivity
  constructor
  · calc
      -(1/32:ℝ) = (∑ j ∈ range (order s+1), weight (order s) j t) * (-(1/32)) := by rw [sum_weight, one_mul]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (norm_bounds s c i (by have := Finset.mem_range.mp hj; omega)).1 (hw j)
  · calc
      _ ≤ (∑ j ∈ range (order s+1), weight (order s) j t) * (9/5) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (norm_bounds s c i (by have := Finset.mem_range.mp hj; omega)).2 (hw j)
      _ = _ := by rw [sum_weight, one_mul]

-- A real point between the endpoints of a finite chain belongs to an edge.
private theorem edge_of_between (g : ℕ → ℝ) (N : ℕ) (x : ℝ)
    (hx : g 0 ≤ x) (hN : x ≤ g (N+1)) :
    ∃ i ≤ N, g i ≤ x ∧ x ≤ g (i+1) := by
  induction N with
  | zero => exact ⟨0, le_rfl, hx, hN⟩
  | succ N ih =>
    by_cases h : x ≤ g (N+1)
    · obtain ⟨i,hi,hl,hr⟩ := ih h
      exact ⟨i, by omega, hl, hr⟩
    · exact ⟨N+1, le_rfl, (lt_of_not_ge h).le, hN⟩

private theorem piece_bounds (s : Fin 9) (c : Fin 3) (x : ℝ)
    (hl : ((32*(ends s c).1 : ℤ):ℝ) ≤ x) (hr : x ≤ ((32*(ends s c).2 : ℤ):ℝ)) :
    -(1/32:ℝ) ≤ scaledSpline s x ∧ scaledSpline s x ≤ 9/5 := by
  let g (i : ℕ) : ℝ := ((ends s c).1:ℝ)*(32-(i:ℝ))+(i:ℝ)*(ends s c).2
  obtain ⟨j,hj,hjl,hjr⟩ := edge_of_between g 31 x (by simpa [g, mul_comm] using hl)
    (by simpa [g, mul_comm] using hr)
  let i : Fin 32 := ⟨j, by omega⟩
  let u := (grid s c i).1
  let w := (grid s c i).2
  have hu : (u:ℝ) = g j := by
    rcases he : ends s c with ⟨p,q⟩
    simp [u,grid,he,g,i]
  have hw : (w:ℝ) = g (j+1) := by
    rcases he : ends s c with ⟨p,q⟩
    simp [w,grid,he,g,i]; ring
  have huw : (0:ℝ) < (w:ℝ)-u := by exact_mod_cast sub_pos.mpr (geometry s c i).1
  let t := (x-u)/((w:ℝ)-u)
  have ht₀ : 0 ≤ t := div_nonneg (by linarith only [hu,hjl]) huw.le
  have ht₁ : t ≤ 1 := (div_le_one huw).2 (by linarith only [hw,hjr])
  have e : inside u w t = x := by unfold inside t; field_simp [huw.ne']; ring
  have h := cell_bounds s c i t ht₀ ht₁
  change _ ≤ scaledSpline s (inside u w t) ∧ scaledSpline s (inside u w t) ≤ _ at h
  rwa [e] at h

/-- Uniform real enclosure on the entire nonnegative half-line for all nine splines.
In particular shift by 283/320 to obtain sup norm ≤ 293/320 < 1. -/
theorem witness_bounds (s : Fin 9) (x : ℝ) (hx : 0 ≤ x) :
    -(1/32:ℝ) ≤ scaledSpline s x ∧ scaledSpline s x ≤ 9/5 := by
  by_cases ha : x ≤ ((32*(knots s).1:ℤ):ℝ)
  · exact piece_bounds s 0 x (by simpa [ends] using hx) (by simpa [ends] using ha)
  by_cases hb : x ≤ ((32*(knots s).2.1:ℤ):ℝ)
  · exact piece_bounds s 1 x (by simpa [ends] using (lt_of_not_ge ha).le) (by simpa [ends] using hb)
  by_cases hc : x ≤ ((32*(knots s).2.2:ℤ):ℝ)
  · exact piece_bounds s 2 x (by simpa [ends] using (lt_of_not_ge hb).le) (by simpa [ends] using hc)
  have hn : 0 < order s := by unfold order; omega
  simp only [scaledSpline, max_eq_right (sub_nonpos_of_le (lt_of_not_ge ha).le),
    max_eq_right (sub_nonpos_of_le (lt_of_not_ge hb).le),
    max_eq_right (sub_nonpos_of_le (lt_of_not_ge hc).le), zero_pow hn.ne',
    mul_zero, sub_zero, add_zero, zero_div]
  norm_num

theorem centered_witness_bound (s : Fin 9) (x : ℝ) (hx : 0 ≤ x) :
    |scaledSpline s x - 283/320| ≤ 293/320 := by
  have ⟨hl,hu⟩ := witness_bounds s x hx
  rw [abs_le]
  constructor <;> linarith

/-- For the 40 spline pairs the real endpoint test strictly exceeds both (6)'s near
bound with its original fractional exponent and the applicable central bound. -/
theorem strict_real_comparison (s : Fin 9) (k : Fin 12) (hs : usesSpline (order s) k.val = true) :
    ((central (order s) k.val : ℚ):ℝ) < ((jet s k.val : ℚ):ℝ) ∧
    ((nearPref (order s) k.val : ℚ):ℝ) *
      (((nearBase (order s) k.val : ℚ):ℝ) ^ ((k.val:ℝ)/(order s:ℝ))) <
      ((jet s k.val : ℚ):ℝ) := by
  obtain ⟨hp,hc,hn⟩ := strict_comparisons s k hs
  constructor
  · exact_mod_cast hc
  · let p : ℝ := ((nearPref (order s) k.val : ℚ):ℝ)
    let b : ℝ := ((nearBase (order s) k.val : ℚ):ℝ)
    let J : ℝ := ((jet s k.val : ℚ):ℝ)
    have hJ : 0 < J := by dsimp only [J]; exact_mod_cast hp
    have hb' : (0:ℚ) ≤ nearBase (order s) k.val := by unfold nearBase; positivity
    have hb : 0 ≤ b := by dsimp only [b]; exact_mod_cast hb'
    have ho : (order s : ℝ) ≠ 0 := by unfold order; positivity
    have he : (b^((k.val:ℝ)/(order s:ℝ)))^order s = b^k.val := by
      rw [← Real.rpow_natCast _ (order s), ← Real.rpow_mul hb, div_mul_cancel₀ _ ho,
        Real.rpow_natCast]
    have hn' : p^order s * b^k.val < J^order s := by dsimp only [p,b,J]; exact_mod_cast hn
    change p*b^((k.val:ℝ)/(order s:ℝ)) < J
    by_contra! h
    have hle := pow_le_pow_left₀ hJ.le h (order s)
    rw [mul_pow, he] at hle
    linarith only [hle,hn']

#print axioms strict_real_comparison

#print axioms witness_bounds
#print axioms centered_witness_bound

end KiwiLean.R411.Spline
