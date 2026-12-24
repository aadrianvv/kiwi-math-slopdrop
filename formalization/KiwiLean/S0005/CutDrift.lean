import KiwiLean.S0005.CutPolar

/-! # A heat potential with nonnegative drift outside a disk

Adding a second copy of the short interval [a,2a] reverses the sign of
the drift whenever the squared distance to the origin exceeds 48a. -/
noncomputable section
namespace KiwiLean.S0005.Cut
open MeasureTheory Real Set
set_option autoImplicit false

variable {a b d u : ℝ} {z : ℂ}

theorem heat_double (ha : 0 < a) (hu : a ≤ u) (hu' : u ≤ 2*a) (r : 48*a ≤ ‖z‖^2) :
    2 * heat u z ≤ heat (u+a) z := by
  have up := ha.trans_le hu
  have gap : 3 + -‖z‖^2 / (2*u) ≤ -‖z‖^2 / (2*(u+a)) := by
    have m := mul_le_mul hu' (add_le_add_left hu' a) (by positivity) (by positivity)
    field_simp
    nlinarith only [m,mul_le_mul_of_nonneg_right r ha.le,sq_nonneg a]
  have low : 4 ≤ exp 3 := by linarith [Real.add_one_le_exp 3]
  have e := Real.exp_le_exp.mpr gap
  rw [exp_add] at e
  have f := (mul_le_mul_of_nonneg_right low (exp_pos _).le).trans e
  unfold heat
  rw [← mul_div_assoc,div_le_div_iff₀ up (by positivity)]
  nlinarith only [mul_le_mul_of_nonneg_right f up.le,
    mul_le_mul_of_nonneg_right hu (exp_pos (-‖z‖^2 / (2*u))).le]

theorem pot_double (ha : 0 < a) (hd : 0 ≤ d) (hd' : d ≤ a) (r : 48*a ≤ ‖z‖^2) :
    2 * pot a (a+d) z ≤ pot (2*a) (2*a+d) z := by
  have e : a ≤ a+d := by linarith
  unfold pot
  rw [← intervalIntegral.integral_const_mul,show 2*a+d = a+d+a by ring, two_mul,
    ← intervalIntegral.integral_comp_add_right (fun u => heat u z) a]
  have c : ContinuousOn (fun u => heat (u+a) z) (uIcc a (a+d)) := by
    rw [uIcc_of_le e]
    unfold heat
    have pos : ∀ u ∈ Icc a (a+d), u+a ≠ 0 :=
      fun u hu => (add_pos (ha.trans_le hu.1) ha).ne'
    fun_prop (disch := intros; simp_all)
  apply intervalIntegral.integral_mono_on e ((heat_on ha e z).const_mul _) c.intervalIntegrable
  exact fun u hu => heat_double ha hu.1 (hu.2.trans (by linarith)) r

def test (a b : ℝ) (z : ℂ) := pot a b z + pot a (2*a) z

theorem pot_split (ha : 0 < a) (hab : a ≤ b) {c : ℝ} (hbc : b ≤ c) (z : ℂ) :
    pot a b z + pot b c z = pot a c z :=
  intervalIntegral.integral_add_adjacent_intervals (heat_on ha hab z)
    (heat_on (ha.trans_le hab) hbc z)

theorem shift_test (ha : 0 < a) (hd : 0 ≤ d) (hd' : d ≤ a) (hb : 2*a+d ≤ b)
    (r : 48*a ≤ ‖z‖^2) :
    test a b z ≤ pot (a+d) b z + pot (a+d) (2*a+d) z := by
  have e : a ≤ a+d := by linarith
  unfold test
  linarith only [pot_double ha hd hd' r, pot_split ha e (show a+d ≤ b by linarith) z,
    pot_split ha e (show a+d ≤ 2*a+d by linarith) z,
    pot_split ha (show a ≤ 2*a by linarith) (show 2*a ≤ 2*a+d by linarith) z]

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} {W : ℝ → Ω → ℂ}
  [IsProbabilityMeasure μ] {s t : ℝ} {A : Set Ω}

theorem test_int (h : Brownian μ W) (ha : 0 < a) (hb : a ≤ b) (t : ℝ) :
    Integrable (fun ω => test a b (W t ω)) μ :=
  (pot_int ha hb (h.at_meas t)).add (pot_int ha (show a ≤ 2*a by linarith) (h.at_meas t))

theorem test_step (h : Brownian μ W) (ha : 0 < a) (hb : 2*a ≤ b-t)
    (hs : 0 ≤ s) (hst : s < t) (ht : t ≤ 1) (small : t-s ≤ a)
    (p : Past W s A) (safe : ∀ ω ∈ A, 48*a ≤ ‖W s ω‖^2) :
    ∫ ω in A, test a (b-s) (W s ω) ∂μ ≤ ∫ ω in A, test a (b-t) (W t ω) ∂μ := by
  have m := h.at_meas t
  have g : a ≤ 2*a := by linarith
  have b' : a ≤ b-t := g.trans hb
  have pos : 0 < a+(t-s) := by linarith
  have r : 2*a+(t-s) ≤ b-s := by linarith
  have j := h.at_meas s
  change _ ≤ ∫ ω in A, pot a (b-t) (W t ω) + pot a (2*a) (W t ω) ∂μ
  rw [integral_add (pot_int ha b' m).integrableOn (pot_int ha g m).integrableOn,
    pot_test h ha b' hs hst ht p,pot_test h ha g hs hst ht p,
    show b-t+(t-s) = b-s by ring,
    ← integral_add (pot_int pos (show a+(t-s) ≤ b-s by linarith) j).integrableOn
      (pot_int pos (show a+(t-s) ≤ 2*a+(t-s) by linarith) j).integrableOn]
  exact setIntegral_mono_on (test_int h ha (by linarith) s).integrableOn
    (((pot_int pos (show a+(t-s) ≤ b-s by linarith) j).add
      (pot_int pos (show a+(t-s) ≤ 2*a+(t-s) by linarith) j)).integrableOn)
    (p.meas h) fun ω hw => shift_test ha (sub_nonneg.mpr hst.le) small r (safe ω hw)

#print axioms pot_double
#print axioms test_step
end KiwiLean.S0005.Cut
