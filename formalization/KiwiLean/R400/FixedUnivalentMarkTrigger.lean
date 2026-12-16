import KiwiLean.R400.FixedUnivalentResidues
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# The geometric trigger for FIXED-COUNTS.md §5

After the variational argument, the active geometry is either an
antipodal pair or three unit marks with positive balanced weights.
These exact alternatives force one |P′|≥2 and hence one marked
Re L > .69. The variational derivation is not assumed proved here.
-/

namespace KiwiLean.R400.FixedUnivalentMarkTrigger

open FixedUnivalentResidues
noncomputable section

inductive ActiveGeometry (a b c : ℂ) : Prop
  | antipodalAB (unit : ‖a‖ = 1) (opposite : b = -a)
  | antipodalAC (unit : ‖a‖ = 1) (opposite : c = -a)
  | antipodalBC (unit : ‖b‖ = 1) (opposite : c = -b)
  | threePositive (aUnit : ‖a‖ = 1) (bUnit : ‖b‖ = 1) (cUnit : ‖c‖ = 1)
      {aw bw cw : ℝ} (ap : 0 < aw) (bp : 0 < bw) (cp : 0 < cw)
      (balance : (aw:ℂ)*a+(bw:ℂ)*b+(cw:ℂ)*c = 0)

def MarkDerivativeLarge (a b c : ℂ) : Prop :=
  2 ≤ ‖(a-b)*(a-c)‖ ∨ 2 ≤ ‖(b-a)*(b-c)‖ ∨ 2 ≤ ‖(c-a)*(c-b)‖

private theorem antipodal_first {a b c : ℂ} (unit : ‖a‖ = 1) (opposite : b = -a) :
    2 ≤ ‖(a-b)*(a-c)‖ ∨ 2 ≤ ‖(b-a)*(b-c)‖ := by
  have ab : ‖a-b‖ = 2 := by
    rw [opposite, sub_neg_eq_add, ← two_mul, norm_mul, unit]
    norm_num
  have ba : ‖b-a‖ = 2 := (norm_sub_rev b a).trans ab
  have tri := norm_add_le (a-c) (c-b)
  rw [show a-c+(c-b)=a-b by ring, ab, norm_sub_rev c b] at tri
  by_cases first : (1:ℝ) ≤ ‖a-c‖
  · left
    rw [norm_mul, ab]
    linarith
  · right
    rw [norm_mul, ba]
    linarith

private theorem unit_normSq {x : ℂ} (unit : ‖x‖ = 1) : Complex.normSq x = 1 := by
  rw [← Complex.sq_norm, unit]
  norm_num

/-- Weighted chord square identity obtained by expanding the actual
two-dimensional norms, not by invoking a triangle angle. -/
private theorem chord_identity {x y : ℂ} (xu : ‖x‖ = 1) (yu : ‖y‖ = 1) (p q : ℝ) :
    ‖(p:ℂ)*x+(q:ℂ)*y‖^2 + p*q*‖x-y‖^2 = (p+q)^2 := by
  have nX := unit_normSq xu
  have nY := unit_normSq yu
  rw [Complex.sq_norm, Complex.sq_norm]
  simp only [Complex.normSq_apply] at nX nY ⊢
  simp only [Complex.add_re, Complex.add_im, Complex.mul_re, Complex.mul_im, Complex.sub_re,
    Complex.sub_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero, add_zero]
  linear_combination (p^2+p*q)*nX + (q^2+p*q)*nY

private theorem chord_sq_ge_two {a b c : ℂ} (aUnit : ‖a‖=1) (bUnit : ‖b‖=1) (cUnit : ‖c‖=1)
    {aw bw cw : ℝ} (ap : 0 < aw) (bp : 0 ≤ bw) (cp : 0 < cw) (bc : bw ≤ cw)
    (eq : (aw:ℂ)*a + (cw:ℂ)*c = -((bw:ℂ)*b)) : 2 ≤ ‖a-c‖^2 := by
  have e := chord_identity aUnit cUnit aw cw
  rw [eq, norm_neg, norm_mul, bUnit, mul_one, Complex.norm_real, Real.norm_eq_abs,
    abs_of_nonneg bp] at e
  have wb := pow_le_pow_left₀ bp bc 2
  have fact : aw*cw*2 ≤ aw*cw*‖a-c‖^2 := by nlinarith
  exact le_of_mul_le_mul_left fact (mul_pos ap cp)

private theorem largest_two_chords {a b c : ℂ} (aUnit : ‖a‖=1) (bUnit : ‖b‖=1) (cUnit : ‖c‖=1)
    {aw bw cw : ℝ} (ap : 0 < aw) (bp : 0 < bw) (cp : 0 < cw) (ac : aw ≤ cw) (bc : bw ≤ cw)
    (balance : (aw:ℂ)*a+(bw:ℂ)*b+(cw:ℂ)*c = 0) : 2 ≤ ‖(c-a)*(c-b)‖ := by
  have x := chord_sq_ge_two aUnit bUnit cUnit ap bp.le cp bc
    (by linear_combination balance)
  have y := chord_sq_ge_two bUnit aUnit cUnit bp ap.le cp ac
    (by linear_combination balance)
  rw [norm_sub_rev a c] at x
  rw [norm_sub_rev b c] at y
  have one : Real.sqrt 2 ≤ ‖c-a‖ := (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    (by rwa [Real.sq_sqrt (by norm_num)])
  have two : Real.sqrt 2 ≤ ‖c-b‖ := (sq_le_sq₀ (Real.sqrt_nonneg _) (norm_nonneg _)).mp
    (by rwa [Real.sq_sqrt (by norm_num)])
  rw [norm_mul]
  calc
    2 = Real.sqrt 2 * Real.sqrt 2 := by rw [← pow_two, Real.sq_sqrt (by norm_num)]
    _ ≤ _ := mul_le_mul one two (Real.sqrt_nonneg _) (norm_nonneg _)

theorem activeGeometry_large {a b c : ℂ} (g : ActiveGeometry a b c) : MarkDerivativeLarge a b c := by
  unfold MarkDerivativeLarge
  cases g with
  | antipodalAB unit opposite =>
      rcases antipodal_first (c := c) unit opposite with left | right
      · exact Or.inl left
      · exact Or.inr (Or.inl right)
  | antipodalAC unit opposite =>
      rcases antipodal_first (c := b) unit opposite with left | right
      · exact Or.inl (by simpa only [mul_comm (a-c)] using left)
      · exact Or.inr (Or.inr right)
  | antipodalBC unit opposite =>
      rcases antipodal_first (c := a) unit opposite with left | right
      · exact Or.inr (Or.inl (by simpa only [mul_comm (b-c)] using left))
      · exact Or.inr (Or.inr (by simpa only [mul_comm (c-b)] using right))
  | @threePositive aUnit bUnit cUnit aw bw cw ap bp cp balance =>
      by_cases ac : aw ≤ cw
      · by_cases bc : bw ≤ cw
        · exact Or.inr (Or.inr (largest_two_chords aUnit bUnit cUnit ap bp cp ac bc balance))
        · have e := largest_two_chords aUnit cUnit bUnit ap cp bp (by linarith : aw ≤ bw)
            (by linarith : cw ≤ bw)
            (show (aw:ℂ)*a+(cw:ℂ)*c+(bw:ℂ)*b=0 by linear_combination balance)
          exact Or.inr (Or.inl e)
      · by_cases ab : aw ≤ bw
        · have e := largest_two_chords aUnit cUnit bUnit ap cp bp ab (by linarith : cw ≤ bw)
            (show (aw:ℂ)*a+(cw:ℂ)*c+(bw:ℂ)*b=0 by linear_combination balance)
          exact Or.inr (Or.inl e)
        · have e := largest_two_chords bUnit cUnit aUnit bp cp ap (by linarith : bw ≤ aw)
            (by linarith : cw ≤ aw)
            (show (bw:ℂ)*b+(cw:ℂ)*c+(aw:ℂ)*a=0 by linear_combination balance)
          exact Or.inl e

theorem marked_trigger_of_residues {L : ℂ → ℂ} {a b c : ℂ}
    (res : Residues L a b c) (large : MarkDerivativeLarge a b c) :
    ∃ z : ℂ, (z=a ∨ z=b ∨ z=c) ∧ 69/100 < (L z).re := by
  have convert_trigger (z : ℂ) (h : 2 ≤ ‖Complex.exp (L z)‖) : 69/100 < (L z).re := by
    rw [Complex.norm_exp] at h
    have e := Real.log_le_log (by norm_num : (0:ℝ)<2) h
    rw [Real.log_exp] at e
    linarith [Real.log_two_gt_d9]
  rcases large with first | second | third
  · refine ⟨a, Or.inl rfl, convert_trigger a ?_⟩
    rwa [res.atZero, norm_neg]
  · refine ⟨b, Or.inr (Or.inl rfl), convert_trigger b ?_⟩
    rwa [res.atFirstOne]
  · refine ⟨c, Or.inr (Or.inr rfl), convert_trigger c ?_⟩
    rwa [res.atSecondOne]

end
end KiwiLean.R400.FixedUnivalentMarkTrigger
