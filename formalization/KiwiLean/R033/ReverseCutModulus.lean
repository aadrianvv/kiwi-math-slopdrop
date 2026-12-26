import KiwiLean.R033.ReversePulseLipschitz

/-! Translate a physical cut to time s. On every interval [l,∞) its
low-frequency part has a deterministic Lipschitz bound proportional to
the same random height that controls the two physical tails. -/

set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM

def reverseMod (s l : ℝ) : ℝ := 3 * exp ((s-l)/2) * (1 + exp (s-l))

theorem reverseMod_pos (s l : ℝ) : 0 < reverseMod s l := by unfold reverseMod; positivity

theorem reverse_pulse_modulus (F : FBM (1/2)) {a b c l x t : ℝ}
    (ap : 0 < a) (ab : a < b) (cap : b ≤ a+a) (low : log a ≤ c)
    (s : ℝ) (lx : l ≤ x) (lt : l ≤ t) (w : F.Ω) :
    |brownianPulse F ab.le (x+(c-s)) w - brownianPulse F ab.le (t+(c-s)) w| ≤
      sqrt 2 * blockHeight F a w * exp (-|log a-c|/2) * reverseMod s l * |x-t| := by
  let W := fun y => F.B (y-a) w
  have bound : ∀ y ∈ Icc a b, |W y| ≤ ‖F.block a w‖ := by
    intro y hy
    have H : |F.block a w (rescale a (y-a))| ≤ ‖F.block a w‖ :=
      (F.block a w).norm_coe_le_norm _
    rw [F.block_rescale ap (sub_nonneg.mpr hy.1) (by linarith only [cap,hy.2])] at H
    exact H
  have inc := primitiveOutput_lipschitz ap ab.le cap W
    ((F.paths w).comp (continuous_id.sub continuous_const)) bound
    (add_le_add_left lx (c-s)) (add_le_add_left lt (c-s))
  rw [brownianPulse_physical F ab,brownianPulse_physical F ab]
  rw [add_sub_add_right_eq_sub] at inc
  have freq : exp (-(l+(c-s))) * a ≤ exp (s-l) := by
    calc
      _ = exp (-(l+(c-s))) * exp (log a) := by rw [exp_log ap]
      _ ≤ _ := by rw [← exp_add]; exact exp_le_exp.mpr (by linarith only [low])
  have scale : exp (-(l+(c-s))/2) * sqrt a = exp (-|log a-c|/2) * exp ((s-l)/2) := by
    rw [abs_of_nonpos (sub_nonpos.mpr low),← exp_add,
      show sqrt a = exp (log a/2) by rw [exp_half,exp_log ap],← exp_add]
    congr 1; ring
  have hn := blockHeight_nonneg F a w
  have prod : ‖F.block a w‖ = sqrt a * blockHeight F a w := by
    unfold blockHeight; field_simp
  apply inc.trans
  rw [prod,← mul_assoc, mul_assoc (3*sqrt 2),scale]
  unfold reverseMod
  calc
    _ ≤ 3 * sqrt 2 * (exp (-|log a-c|/2) * exp ((s-l)/2)) *
        blockHeight F a w * (1 + exp (s-l)) * |x-t| := by gcongr
    _ = _ := by ring

theorem reverse_half_modulus (F : FBM (1/2)) (h : ℕ) (e : ℕ → F.Ω)
    (c s : ℝ) {l x t : ℝ} (lx : l ≤ x) (lt : l ≤ t) :
    |physicalHalfRead F h e c false (x+(c-s)) - physicalHalfRead F h e c false (t+(c-s))| ≤
      physicalCutHeight F h e c * reverseMod s l * |x-t| := by
  unfold physicalHalfRead splitRead physicalCutHeight cutHeight
  rw [← sum_sub_distrib,sum_mul,sum_mul]
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply sum_le_sum
  intro i hi
  by_cases le : c ≤ cutClock i
  · simp only [le,decide_true,Bool.true_eq_false,ite_false,sub_self,abs_zero]
    have hn := blockHeight_nonneg F (actualStart i) (e i)
    have mp := reverseMod_pos s l
    positivity
  simp only [le,decide_false,ite_true]
  let a := actualStart i
  let b := min ((h:ℝ)+2) (a+2*((2^i:ℕ):ℝ))
  have ab : a < b := lt_min (actualStart_cover_lt (mem_range.mp hi))
    (lt_add_of_pos_right _ (by positivity))
  have cap : b ≤ a+a := by
    apply (min_le_right ..).trans_eq
    simp only [a,actualStart,Nat.cast_pow,Nat.cast_ofNat]
  unfold ordinaryRefPulse
  rw [clipBrownRead_lt F ab]
  exact reverse_pulse_modulus F (actualStart_pos i) ab cap (le_of_not_ge le) s lx lt (e i)

#print axioms reverse_half_modulus
end KiwiLean.R033
