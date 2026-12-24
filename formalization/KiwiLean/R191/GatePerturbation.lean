import KiwiLean.R191.GateChart

/-!
# R191 lower bounds: perturbation of gate coordinates

With q the ideal chart, write a point z in the affine frame of the
actual old gate observations. Each coordinate differs from q(z) by
at most the gate radius times the sum of absolute coordinates. Summing
this error estimate and absorbing it gives uniform control on the cap,
and relative control (with respect to the rear coordinate) below it.
-/

set_option autoImplicit false

open MeasureTheory AffineMap Module Finset

namespace KiwiLean.R191

variable {d : ℕ} {K C : Set (Ambient d)} {q : GateChart K C}
    {b : AffineBasis (Option (Fin d)) ℝ (Ambient d)}

theorem chart_affine_expansion (b : AffineBasis (Option (Fin d)) ℝ (Ambient d))
    (u : Ambient d →ᵃ[ℝ] ℝ) (z : Ambient d) :
    u z = ∑ i, b.coord i z * u (b i) := by
  conv_lhs => rw [← b.affineCombination_coord_eq_self z]
  rw [Finset.map_affineCombination _ _ _ (b.sum_coord_apply_eq_one z)]
  exact Finset.affineCombination_eq_linear_combination univ (u ∘ b) _ (b.sum_coord_apply_eq_one z)

/-- All gate observations are in the prescribed coordinate neighborhoods. -/
def GateChart.Close (q : GateChart K C) (b : AffineBasis (Option (Fin d)) ℝ (Ambient d)) :
    Prop := ∀ j i, |q.q i (b j) - q.q i (q.p j)| ≤ gateRadius d

private theorem GateChart.Close.coord_error (h : q.Close b) (z : Ambient d) (i : Option (Fin d)) :
    |q.q i z - b.coord i z| ≤ (∑ j, |b.coord j z|) * gateRadius d := by
  have he : b.coord i z = ∑ j, b.coord j z * q.q i (q.p j) := by
    simp [q.values]
  rw [chart_affine_expansion b,show b.coord i z = _ from he,← sum_sub_distrib,sum_mul]
  refine le_trans (abs_sum_le_sum_abs _ _) (sum_le_sum ?_)
  intro j _
  rw [← mul_sub,abs_mul]
  exact mul_le_mul_of_nonneg_left (h j i) (abs_nonneg _)

/-- Uniform chart stability with respect to the scale M. -/
theorem GateChart.Close.stable (h : q.Close b) {z : Ambient d} {M : ℝ} (hm : 0 ≤ M)
    (hz : ∀ i, |q.q i z| ≤ 10*M) (i : Option (Fin d)) :
    |q.q i z - b.coord i z| ≤ gateGap d / 4 * M := by
  let L := ∑ j, |b.coord j z|
  have hl : 0 ≤ L := sum_nonneg fun _ _ => abs_nonneg _
  have hsum : L ≤ ((d:ℝ)+1) * (10*M + L * gateRadius d) := by
    calc
      _ ≤ ∑ _j : Option (Fin d), (10*M + L * gateRadius d) := by
        refine sum_le_sum fun j _ => ?_
        have h₁ := abs_le.mp (hz j)
        have h₂ : -(L * gateRadius d) ≤ q.q j z - b.coord j z ∧
            q.q j z - b.coord j z ≤ L * gateRadius d := abs_le.mp (h.coord_error z j)
        rw [abs_le]
        constructor <;> linarith
      _ = _ := by simp [mul_add]
  have he : ((d:ℝ)+1) * gateRadius d = gateGap d / 100 := by
    unfold gateRadius
    field_simp
  have hsmall : ((d:ℝ)+1) * gateRadius d ≤ 1/2 := by rw [he]; linarith [gateGap_small d]
  have hL : L ≤ 20 * M * ((d:ℝ)+1) := by
    linarith [mul_le_mul_of_nonneg_left hsmall hl]
  refine (h.coord_error z i).trans ((mul_le_mul_of_nonneg_right hL (gateRadius_pos d).le).trans ?_)
  rw [mul_assoc (20*M),he]
  nlinarith [mul_nonneg hm (gateGap_pos d).le]

theorem GateChart.Close.tip (h : q.Close b) {z y : Ambient d} (hz : z ∈ C)
    (hy : ∀ i, |q.q i z - q.q i y| ≤ gateRadius d) (i : Option (Fin d)) :
    |b.coord i z - q.q i y| ≤ gateGap d / 2 := by
  have hh := abs_le.mp (h.stable (z := z) zero_le_one
    (by simpa using q.bounded z hz) i)
  have he := abs_le.mp ((hy i).trans (gateRadius_le d))
  rw [abs_le]
  constructor <;> linarith [gateGap_pos d]

theorem GateChart.Close.minus_mem (h : q.Close b) {w : Ambient d} (hw : w ∈ C)
    (hminus : ∀ i, |q.q i w - q.q i q.y| ≤ gateRadius d) :
    w ∈ convexHull ℝ (Set.range b) := by
  rw [b.convexHull_eq_nonneg_coord]
  intro i
  have hh := (abs_le.mp (h.tip hw hminus i)).1
  cases i with
  | none => linarith [q.below,gateGap_pos d]
  | some i => linarith [q.sides_y i,gateGap_pos d]

theorem GateChart.Close.plus_out (h : q.Close b) {x : Ambient d} (hx : x ∈ C)
    (hplus : ∀ i, |q.q i x - q.q i q.x| ≤ gateRadius d) :
    b.coord none x < 0 ∧ ∀ i, -10 * b.coord none x < b.coord (some i) x := by
  have hh := abs_le.mp (h.tip hx hplus none)
  refine ⟨by linarith [q.above,gateGap_pos d],?_⟩
  intro i
  have hs := (abs_le.mp (h.tip hx hplus (some i))).1
  linarith [q.sides_x i,q.above,gateGap_pos d]

theorem GateChart.Close.outside_cone (h : q.Close b) {z : Ambient d} (hz : z ∈ K) (hn : z ∉ C) :
    0 < b.coord none z ∧ ∀ i, -10 * b.coord none z ≤ b.coord (some i) z := by
  obtain ⟨hop,hout⟩ := q.outside z hz hn
  have hp := zero_lt_one.trans_le hop
  have hbound (i) : |q.q i z| ≤ 10 * q.q none z := (hout i).trans (by linarith)
  have he (i) := abs_le.mp ((h.stable hp.le hbound i).trans
    (mul_le_mul_of_nonneg_right (by linarith [gateGap_small d] : gateGap d / 4 ≤ 1/2) hp.le))
  refine ⟨by linarith [he none],?_⟩
  intro i
  linarith [he none,he (some i),(abs_le.mp (hout (some i))).1]

end KiwiLean.R191
