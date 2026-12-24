import KiwiLean.R404.MixUnsafe

/-! # A fifth-channel bound uniform in both endpoints -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
open Set Filter MeasureTheory Nolin Nolin.Gates Clock PivotalAngle
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open KiwiLean.R398.Arm.Transform.Stop.Peel
open scoped Classical
open GPSLocal GPSMarks Real
variable {s r b t n m : ℕ} {S : Set Site} {E F : Set Config} {ε : ℝ}

variable {B N : ℕ} {K L : ℝ}

theorem ratio_gap (s t : ℕ) (rp : 1 ≤ r) (bp : 1 ≤ B) :
    ratio s r * ratio (B*r) t ≤ (2*(B:ℝ))^(5/4:ℝ) * ratio s t := by
  have hp : 0 < (r:ℝ) := by positivity
  unfold ratio
  rw [← mul_rpow (by positivity) (by positivity),← mul_rpow (by positivity) (by positivity)]
  apply rpow_le_rpow (by positivity) _ (by norm_num)
  rw [← mul_div_assoc,← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (by positivity)
  rw [div_mul_eq_mul_div,div_le_iff₀ hp,mul_assoc (2*(B:ℝ)),mul_left_comm (2*(B:ℝ))]
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have := Nat.mul_pos bp rp
  exact_mod_cast (show B*r+1 ≤ 2*B*r by rw [mul_assoc];omega)

theorem power_gap (rp : 1 ≤ r) (bp : 1 ≤ B) :
    (((r:ℝ)+1)/(↑(B*r):ℝ))^2 * (2*(B:ℝ))^(5/4:ℝ) ≤
      4*2^(5/4:ℝ) * (B:ℝ)^(-(3/4:ℝ)) := by
  have hp : 0 < (r:ℝ) := by positivity
  have p : 0 < (B:ℝ) := by positivity
  have le : ((r:ℝ)+1)/(↑(B*r):ℝ) ≤ 2/B := by
    rw [Nat.cast_mul,div_le_div_iff₀ (by positivity) p,mul_comm _ (B:ℝ),mul_left_comm]
    exact mul_le_mul_of_nonneg_left (by have a : (1:ℝ) ≤ r := (by exact_mod_cast rp);linarith) p.le
  apply (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) le 2)
    (by positivity : 0 ≤ (2*(B:ℝ))^(5/4:ℝ))).trans_eq
  rw [mul_rpow (by norm_num) p.le,show -(3/4:ℝ) = 5/4-2 by norm_num,rpow_sub p,rpow_two]
  field_simp
  ring

variable (H : Rates K N) (lp : 1 ≤ L) (five : FiveOrder L)
include H lp five

theorem wrong_bound (bp : 2 ≤ B) (sr : s < r) (rt : B*r < t) (nt : N ≤ t) :
    mass (wrong s r (B*r) t) ≤ (K^3*(2*L)*(4*2^(5/4:ℝ)) * (B:ℝ)^(-(3/4:ℝ))) * charge s t := by
  have kp := zero_lt_one.trans_le H.k1
  have rp : 1 ≤ r := by omega
  have lpos := zero_lt_one.trans_le lp
  have rb : r < B*r := by have := Nat.mul_le_mul_right r bp;omega
  have p := ch_nn s t
  rw [wrong_price rb.le]
  let a := (((r:ℝ)+1)/(↑(B*r):ℝ))^2
  have outer := mul_le_mul (H.upper sr) (H.upper rt) (ch_nn ..)
    ((ch_nn ..).trans (H.upper sr))
  have arms : charge s r * charge (B*r) t ≤
      K^3*((2*(B:ℝ))^(5/4:ℝ)) * charge s t := by
    apply outer.trans
    rw [mul_mul_mul_comm]
    apply (mul_le_mul_of_nonneg_left (ratio_gap s t rp (show 1 ≤ B by omega))
      (mul_self_nonneg K)).trans
    apply (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (H.lower nt (show s < t by omega)) (by positivity : 0 ≤ (2*(B:ℝ))^(5/4:ℝ)))
      (mul_self_nonneg K)).trans_eq
    ring
  rw [mul_right_comm]
  apply (mul_le_mul arms (failure_price five rb) (mass_nn ..) (by positivity)).trans
  change _ * (2*L*a) ≤ _
  apply le_trans _ (mul_le_mul_of_nonneg_right
    (show K^3 * (2*L) * (a * (2*(B:ℝ))^(5/4:ℝ)) ≤ _
      from (mul_le_mul_of_nonneg_left (power_gap rp (show 1 ≤ B by omega))
        (by positivity : 0 ≤ K^3 * (2*L))).trans_eq (by ring)) p)
  exact le_of_eq (by ring)

theorem choose_gap (ep : 0 < ε) :
    ∃ B : ℕ, 3 ≤ B ∧ ∀ {s r t : ℕ}, s < r → B*r < t → N ≤ t →
      mass (wrong s r (B*r) t) ≤ ε * charge s t := by
  have test : Tendsto (fun n : ℕ =>
      K^3*(2*L)*(4*2^(5/4:ℝ)) * (n:ℝ)^(-(3/4:ℝ))) atTop (nhds 0) := by
    simpa only [mul_zero,Function.comp_apply] using
      (((tendsto_rpow_neg_atTop (by norm_num : (0:ℝ) < 3/4)).comp
        tendsto_natCast_atTop_atTop).const_mul (K^3*(2*L)*(4*2^(5/4:ℝ))))
  obtain ⟨B,h,bp⟩ := ((test.eventually_lt_const ep).and (eventually_ge_atTop 3)).exists
  exact ⟨B,bp,fun sr rt nt => (wrong_bound H lp five (by omega : 2 ≤ B) sr rt nt).trans
    (mul_le_mul_of_nonneg_right h.le (ch_nn ..))⟩

#print axioms choose_gap
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Bridge
