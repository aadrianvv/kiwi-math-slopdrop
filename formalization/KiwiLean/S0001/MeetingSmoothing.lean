import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open Set

namespace KiwiLean.S0001

/-- The all-times Nash estimate converts to precisely the Riccati inequality
    used to smooth an arbitrary point mass. -/
theorem nash_riccati (H v e : ℝ) (hH : 0 < H) (hv : 4 ≤ v)
    (hnash : ∀ u > 0, v ≤ u * e + (1 + H / u)) :
    -2 * e ≤ -(v ^ 2) / (4 * H) := by
  have hvp : 0 < v := by linarith
  have h := hnash (4 * H / v) (by positivity)
  have heq : H / (4 * H / v) = v / 4 := by field_simp [ne_of_gt hH, ne_of_gt hvp]
  rw [heq] at h
  have hv2 : v ^ 2 ≤ 8 * H * e := by
    have h' := mul_le_mul_of_nonneg_right h hvp.le
    rw [add_mul, mul_assoc (4 * H / v) e v, mul_comm e v, ← mul_assoc, div_mul_cancel₀ _ (ne_of_gt hvp)] at h'
    nlinarith [mul_nonneg hvp.le (sub_nonneg.mpr hv)]
  apply (le_div_iff₀ (by positivity : 0 < 4 * H)).2
  nlinarith

/-- Integrating the reciprocal differential inequality gives `v(H) ≤ 4`
    with no dependence on the initial magnitude of the squared norm. -/
theorem reciprocal_smoothing (H : ℝ) (v d : ℝ → ℝ)
    (hH : 0 < H) (hv : ∀ t ∈ Icc 0 H, HasDerivAt v (d t) t)
    (hanti : AntitoneOn v (Icc 0 H))
    (hd : ∀ t ∈ Icc 0 H, 4 ≤ v t → d t ≤ -(v t)^2 / (4 * H)) :
    v H ≤ 4 := by
  by_contra hn
  have h4 : 4 < v H := lt_of_not_ge hn
  have hpos : ∀ t ∈ Icc 0 H, 4 < v t := fun t ht =>
    h4.trans_le (hanti ht ⟨hH.le, le_rfl⟩ ht.2)
  let F : ℝ → ℝ := fun t => (v t)⁻¹ - t / (4 * H)
  have hF : ∀ t ∈ Icc 0 H, HasDerivAt F (-d t / (v t)^2 - 1 / (4 * H)) t := by
    intro t ht
    exact ((hv t ht).inv (by linarith [hpos t ht])).sub ((hasDerivAt_id t).div_const _)
  have hnonneg : ∀ t ∈ Icc 0 H, 0 ≤ -d t / (v t)^2 - 1 / (4 * H) := by
    intro t ht
    have h := hd t ht (hpos t ht).le
    have hsq : 0 < (v t)^2 := by have := hpos t ht; positivity
    have ht' : 0 < 4 * H := by positivity
    apply sub_nonneg.mpr
    apply (le_div_iff₀ hsq).2
    rw [div_mul_eq_mul_div, one_mul]
    rw [neg_div] at h
    linarith
  have hmono : MonotoneOn F (Icc 0 H) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 H)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF t (interior_subset ht)).deriv]
      exact hnonneg t (interior_subset ht)
  have hend := hmono (show 0 ∈ Icc 0 H from ⟨le_rfl, hH.le⟩) (show H ∈ Icc 0 H from ⟨hH.le, le_rfl⟩) hH.le
  have hfrac : H / (4 * H) = 1 / 4 := by field_simp [ne_of_gt hH]
  dsimp [F] at hend
  rw [hfrac, zero_div, sub_zero] at hend
  have hh0 : 0 < (v 0)⁻¹ := inv_pos.mpr (by linarith [hpos 0 ⟨le_rfl,hH.le⟩])
  have hq : (v H)⁻¹ < 1 / 4 := by
    rw [← one_div]
    exact div_lt_div_of_pos_left zero_lt_one (by norm_num) h4
  linarith

/-- Exponential decay of the centered variance after smoothing, from the
    pointwise derivative bound `w' ≤ -2 w/H`. -/
theorem gap_decay (H a b : ℝ) (w d : ℝ → ℝ)
    (_hH : 0 < H) (hab : a ≤ b)
    (hw : ∀ t ∈ Icc a b, HasDerivAt w (d t) t)
    (hd : ∀ t ∈ Icc a b, d t ≤ -2 * w t / H) :
    w b ≤ w a * Real.exp (-2 * (b-a) / H) := by
  let F : ℝ → ℝ := fun t => w t * Real.exp (2 * (t-a) / H)
  have hF : ∀ t ∈ Icc a b, HasDerivAt F
      (d t * Real.exp (2 * (t-a) / H) + w t * (Real.exp (2 * (t-a) / H) * (2 / H))) t := by
    intro t ht
    have hd' : HasDerivAt (fun x : ℝ => 2 * (x-a) / H) (2 / H) t := by
      convert (((hasDerivAt_id t).sub_const a).const_mul (2 : ℝ)).div_const H using 1 <;> simp [id]
    exact (hw t ht).mul hd'.exp
  have hanti : AntitoneOn F (Icc a b) := by
    apply antitoneOn_of_deriv_nonpos (convex_Icc a b)
    · exact fun t ht => (hF t ht).continuousAt.continuousWithinAt
    · exact fun t ht => (hF t (interior_subset ht)).differentiableAt.differentiableWithinAt
    · intro t ht
      rw [(hF t (interior_subset ht)).deriv]
      have hh := hd t (interior_subset ht)
      have hh' : d t + w t * (2 / H) ≤ 0 := by
        have he : -2 * w t / H = -(w t * (2 / H)) := by ring
        rw [he] at hh
        linarith
      calc
        _ = (d t + w t * (2/H)) * Real.exp (2*(t-a)/H) := by ring
        _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg hh' (Real.exp_pos _).le
  have hh := hanti (show a ∈ Icc a b from ⟨le_rfl,hab⟩) (show b ∈ Icc a b from ⟨hab,le_rfl⟩) hab
  dsimp [F] at hh
  simp only [sub_self, mul_zero, zero_div, Real.exp_zero, mul_one] at hh
  have hmul := (le_div_iff₀ (Real.exp_pos (2*(b-a)/H))).2 hh
  have he : -2 * (b-a) / H = -(2*(b-a)/H) := by ring
  rwa [he, Real.exp_neg, ← div_eq_mul_inv]

end KiwiLean.S0001
