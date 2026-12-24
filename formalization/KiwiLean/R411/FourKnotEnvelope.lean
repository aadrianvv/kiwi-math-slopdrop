import KiwiLean.R411.SplineEnvelope
import KiwiLean.R411.FourKnotData

/-! Convex-hull bound for the four-knot witnesses, including every point of
each polynomial interval and the entire zero tail. -/
namespace KiwiLean.R411.Spline.Four
open Finset
open scoped BigOperators

private def separated (u w y : ℤ) : Prop := 32*y ≤ u ∨ w ≤ 32*y
private instance (u w y : ℤ) : Decidable (separated u w y) := by unfold separated; infer_instance

private theorem geometry : ∀ (s : Fin 10) (c : Fin 4) (i : Fin 32),
    (grid s c i).1 < (grid s c i).2 ∧
    separated (grid s c i).1 (grid s c i).2 (knots s).a ∧
    separated (grid s c i).1 (grid s c i).2 (knots s).b ∧
    separated (grid s c i).1 (grid s c i).2 (knots s).c ∧
    separated (grid s c i).1 (grid s c i).2 (knots s).d := by decide +kernel

/-- Four-knot witness evaluated in the integer grid parameter
`x = 32·10⁹·y`. -/
noncomputable def scaledSpline (s : Fin 10) (x : ℝ) : ℝ :=
  let n := order s
  (2:ℝ)^(n-1) *
    (2*(max (((32*(knots s).a:ℤ):ℝ)-x) 0)^n -
     2*(max (((32*(knots s).b:ℤ):ℝ)-x) 0)^n +
     2*(max (((32*(knots s).c:ℤ):ℝ)-x) 0)^n -
       (max (((32*(knots s).d:ℤ):ℝ)-x) 0)^n) / (scale:ℝ)^n

private noncomputable def normControl (s : Fin 10) (c : Fin 4) (i : Fin 32) (j : ℕ) : ℝ :=
  (2:ℝ)^(order s-1)*(control s c i j : ℝ)/(scale:ℝ)^(order s)

private lemma norm_bounds (s : Fin 10) (c : Fin 4) (i : Fin 32) {j : ℕ} (hj : j ≤ order s) :
    -(39/20:ℝ) ≤ normControl s c i j ∧ normControl s c i j ≤ 1/20 := by
  have ⟨hl,hu⟩ := controls_bound s c i hj
  have hl' : -(39*(scale:ℝ)^order s) ≤ 20*((2:ℝ)^(order s-1)*(control s c i j:ℝ)) := by
    exact_mod_cast hl
  have hu' : 20*((2:ℝ)^(order s-1)*(control s c i j:ℝ)) ≤ (scale:ℝ)^order s := by
    exact_mod_cast hu
  have hp : 0 < (scale:ℝ)^(order s) := by norm_num [scale]
  unfold normControl
  constructor
  · apply (le_div_iff₀ hp).2
    linarith only [hl']
  · apply (div_le_iff₀ hp).2
    linarith only [hu']

private theorem interpolate (s : Fin 10) (c : Fin 4) (i : Fin 32) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    scaledSpline s (inside (grid s c i).1 (grid s c i).2 t) =
      ∑ j ∈ range (order s+1), weight (order s) j t * normControl s c i j := by
  obtain ⟨huw,ha,hb,hc,hd⟩ := geometry s c i
  have hn : 0 < order s := by unfold order; omega
  simp only [scaledSpline]
  rw [single_interp _ hn _ _ _ huw.le ha t ht₀ ht₁,
    single_interp _ hn _ _ _ huw.le hb t ht₀ ht₁,
    single_interp _ hn _ _ _ huw.le hc t ht₀ ht₁,
    single_interp _ hn _ _ _ huw.le hd t ht₀ ht₁]
  simp only [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib, div_eq_mul_inv, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro j _
  unfold normControl
  rcases hg : grid s c i with ⟨u,w⟩
  simp only [control, hg, Int.cast_sub, Int.cast_mul, Int.cast_add, Int.cast_ofNat]
  ring

private theorem cell_bounds (s : Fin 10) (c : Fin 4) (i : Fin 32) (t : ℝ)
    (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1) :
    -(39/20:ℝ) ≤ scaledSpline s (inside (grid s c i).1 (grid s c i).2 t) ∧
    scaledSpline s (inside (grid s c i).1 (grid s c i).2 t) ≤ 1/20 := by
  rw [interpolate s c i t ht₀ ht₁]
  have hw j : 0 ≤ weight (order s) j t := by
    unfold weight
    have := sub_nonneg.mpr ht₁
    positivity
  constructor
  · calc
      -(39/20:ℝ) = (∑ j ∈ range (order s+1), weight (order s) j t) * (-(39/20)) := by rw [sum_weight, one_mul]
      _ ≤ _ := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (norm_bounds s c i (by have := Finset.mem_range.mp hj; omega)).1 (hw j)
  · calc
      _ ≤ (∑ j ∈ range (order s+1), weight (order s) j t) * (1/20) := by
        rw [Finset.sum_mul]
        apply Finset.sum_le_sum
        intro j hj
        exact mul_le_mul_of_nonneg_left (norm_bounds s c i (by have := Finset.mem_range.mp hj; omega)).2 (hw j)
      _ = _ := by rw [sum_weight, one_mul]

private theorem piece_bounds (s : Fin 10) (c : Fin 4) (x : ℝ)
    (hl : ((32*(ends s c).1 : ℤ):ℝ) ≤ x) (hr : x ≤ ((32*(ends s c).2 : ℤ):ℝ)) :
    -(39/20:ℝ) ≤ scaledSpline s x ∧ scaledSpline s x ≤ 1/20 := by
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

/-- Uniform real enclosure on the entire nonnegative half-line for all ten splines. -/
theorem witness_bounds (s : Fin 10) (x : ℝ) (hx : 0 ≤ x) :
    -(39/20:ℝ) ≤ scaledSpline s x ∧ scaledSpline s x ≤ 1/20 := by
  by_cases ha : x ≤ ((32*(knots s).a:ℤ):ℝ)
  · exact piece_bounds s 0 x (by simpa [ends] using hx) (by simpa [ends] using ha)
  by_cases hb : x ≤ ((32*(knots s).b:ℤ):ℝ)
  · exact piece_bounds s 1 x (by simpa [ends] using (lt_of_not_ge ha).le) (by simpa [ends] using hb)
  by_cases hc : x ≤ ((32*(knots s).c:ℤ):ℝ)
  · exact piece_bounds s 2 x (by simpa [ends] using (lt_of_not_ge hb).le) (by simpa [ends] using hc)
  have hn : 0 < order s := by unfold order; omega
  by_cases hd : x ≤ ((32*(knots s).d:ℤ):ℝ)
  · exact piece_bounds s 3 x (by simpa [ends] using (lt_of_not_ge hc).le) (by simpa [ends] using hd)
  simp only [scaledSpline, max_eq_right (sub_nonpos_of_le (lt_of_not_ge ha).le),
    max_eq_right (sub_nonpos_of_le (lt_of_not_ge hb).le),
    max_eq_right (sub_nonpos_of_le (lt_of_not_ge hc).le),
    max_eq_right (sub_nonpos_of_le (lt_of_not_ge hd).le), zero_pow hn.ne',
    mul_zero, sub_zero, add_zero, zero_div]
  norm_num

#print axioms witness_bounds
end KiwiLean.R411.Spline.Four
