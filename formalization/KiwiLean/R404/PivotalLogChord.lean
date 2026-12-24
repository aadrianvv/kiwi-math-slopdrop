import KiwiLean.R404.PivotalBarrier
import KiwiLean.R398.PeelSegment

/-! # Cubic error of one logarithmic chord

The loss is cubic in the inverse angular separation. Both the tip
and any pair of transported marks satisfy the same estimate.
-/
noncomputable section
namespace KiwiLean.R404.Triangular.PivotalAngle
open Real Set KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel

theorem cot_bound {x L : ℝ} (pos : 1 ≤ L) (far : 1/L ≤ distEnd x) :
    |slope x| ≤ 4*L := by
  have lp := zero_lt_one.trans_le pos
  have b := (kernel_bounds (by positivity) far).1.trans pi_le_four
  rw [← div_eq_mul_one_div,div_le_iff₀ lp] at b
  exact b

theorem chord_taylor {x v L : ℝ} (pos : 1 ≤ L) (far : 1/L ≤ distEnd x)
    (near : |v| ≤ 1/L/2) :
    |logChord (x+v) - logChord x - slope x / 2 * v + (1+slope x^2)/8 * v^2| ≤
      192*L^3 * |v|^3 := by
  have lp := zero_lt_one.trans_le pos
  have dp : 0 < 1/L := by positivity
  have step (t : ℝ) (ht : t ∈ uIcc (0:ℝ) v) : |x+t-x| ≤ 1/L/2 := by
    simpa using (abs_sub_left_of_mem_uIcc ht).trans (by simpa using near)
  have cp (t : ℝ) (ht : t ∈ uIcc (0:ℝ) v) : 0 < chord (x+t) :=
    KiwiLean.R398.Arm.Transform.Radial.sine_pos (angle_interior (half_pos dp) (half_dist far (step t ht)))
  have d₁ (t : ℝ) (ht : t ∈ uIcc (0:ℝ) v) :
      HasDerivAt (fun s => logChord (x+s)) (slope (x+t)/2) t := by
    apply HasDerivAt.congr_deriv ((deriv_logChord (cp t ht)).comp t ((hasDerivAt_id' t).const_add x))
    ring
  have d₂ (t : ℝ) (ht : t ∈ uIcc (0:ℝ) v) :
      HasDerivAt (fun s => slope (x+s)/2) (-(1+slope (x+t)^2)/4) t := by
    apply (((deriv_slope (cp t ht)).comp t ((hasDerivAt_id' t).const_add x)).div_const 2).congr_deriv
    ring
  have lip (t : ℝ) (ht : t ∈ uIcc (0:ℝ) v) :
      |-(1+slope (x+t)^2)/4 - -(1+slope (x+0)^2)/4| ≤ 192*L^3 * |t| := by
    obtain ⟨a,b⟩ := kernel_move dp far (step t ht)
    change |slope (x+t)| ≤ _ at a
    change |slope (x+t)-slope x| ≤ _ at b
    rw [one_div,div_inv_eq_mul] at a
    rw [add_sub_cancel_left,one_div,inv_pow,div_inv_eq_mul] at b
    have sum := (abs_add_le _ _).trans (add_le_add a (cot_bound pos far))
    have q := mul_le_mul b sum (abs_nonneg _) (by positivity)
    rw [add_zero,show -(1+slope (x+t)^2)/4 - -(1+slope x^2)/4 =
      -((slope (x+t)-slope x)*(slope (x+t)+slope x))/4 by ring,abs_div,abs_neg,
      abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)]
    linarith only [q,show 0 ≤ L^3*|t| by positivity]
  have bd := Cardy.scalar_taylor (by positivity : 0 ≤ 192*L^3) d₁ d₂ lip
  rw [add_zero] at bd
  convert bd using 2
  ring

structure ChordStep (L u x y b m t : ℝ) : Prop where
  far : 1/L ≤ distEnd x
  motion : |y-x| ≤ 6*u
  tip : |b| ≤ 2*u
  shift : |y-x-b| ≤ 32*L*u^2
  error : |y-x-b-m*t| ≤ 1536*L^2*u^3

theorem ChordStep.expansion {L u x y b m t : ℝ} (s : ChordStep L u x y b m t)
    (pos : 1 ≤ L) (up : 0 < u) (thin : 100*L*u ≤ 1) :
    |logChord y - logChord x - slope x/2 * (b+m*t) + (1+slope x^2)/8 * b^2| ≤
      50000*L^3*u^3 := by
  have lp := zero_lt_one.trans_le pos
  have width : |y-x| ≤ 1/L/2 := by
    rw [le_div_iff₀ (by norm_num : (0:ℝ)<2),le_div_iff₀ lp]
    linarith only [thin,mul_le_mul_of_nonneg_right s.motion lp.le,mul_pos lp up]
  have a := chord_taylor pos s.far width
  rw [add_sub_cancel] at a
  have a' := a.trans (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (abs_nonneg _) s.motion 3) (by positivity))
  have c := cot_bound pos s.far
  have e := mul_le_mul c s.error (abs_nonneg _) (by positivity)
  rw [← abs_mul] at e
  have q := (abs_add_le _ _).trans (add_le_add s.motion s.tip)
  have r := mul_le_mul s.shift q (abs_nonneg _) (by positivity)
  have sc := pow_le_pow_left₀ (abs_nonneg _) c 2
  rw [sq_abs] at sc
  have hi : |1+slope x^2| ≤ 17*L^2 := by
    rw [abs_of_pos (by positivity : 0 < 1+slope x^2)]
    linarith only [sc,pow_le_pow_left₀ zero_le_one pos 2]
  have b' := mul_le_mul hi r (by positivity) (by positivity)
  rw [← abs_mul,← abs_mul] at b'
  obtain ⟨a₁,a₂⟩ := abs_le.mp a'
  obtain ⟨e₁,e₂⟩ := abs_le.mp e
  obtain ⟨b₁,b₂⟩ := abs_le.mp b'
  apply abs_le.mpr
  constructor <;> linarith only [a₁,a₂,e₁,e₂,b₁,b₂,show 0 < L^3*u^3 by positivity]

#print axioms ChordStep.expansion
end KiwiLean.R404.Triangular.PivotalAngle
