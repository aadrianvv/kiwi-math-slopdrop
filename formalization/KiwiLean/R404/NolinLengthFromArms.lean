import KiwiLean.R404.SubcriticalSquares
import KiwiLean.R404.ProjectionRSW
import KiwiLean.R404.Dec23CoarseOneArmEnvelope

/-! A small physical four-arm window suffices for Nolin's lower length
product. The near-critical estimate is used only along the bias segment
between the minority parameter and the critical point, at scales no
larger than the square being tested. -/

noncomputable section
namespace KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
open Set MeasureTheory Filter KiwiLean.R398.Arm

theorem lower_length_product_of_window {e E K a U d : ℝ} (ep : 0 < e) (eh : e < 1/2)
    (ap : 0 < a)
    (one : ∀ᶠ u : ℝ in atTop, a ≤ u^armExponent * diskProb u ∧ u^armExponent * diskProb u ≤ U)
    (dp : 0 < d) (sharp : Clock.PowerOrder (fun R => Clock.weight (Clock.diskExit R)) d)
    (Ep : 0 < E) (K1 : 1 ≤ K) (window : Clock.Window E K) :
    ∃ g η : ℝ, 0 < g ∧ 0 < η ∧ LowerLengthProduct e g η := by
  obtain ⟨B,C,B0,Cp,diff⟩ := Nolin.square_russo_of_onearm_order ap one K K1
  let z := min E (1/(4+B))
  have pos : 0 < 4+B := by linarith
  have zp : 0 < z := lt_min Ep (one_div_pos.mpr pos)
  have cp : 0 < C * (2:ℝ)^(3/4:ℝ) := by positivity
  suffices safe : ∃ b : ℝ, 0 < b ∧ ∀ (p : Bias) (t : ℕ),
      |(p:ℝ)-(critical:ℝ)| * (t:ℝ)^(3/4:ℝ) ≤ b → Nolin.NoEarlier e p (t+1) by
    obtain ⟨b,bp,good⟩ := safe
    exact lower_length_product_of_guard eh bp good (first_square_exists ep) dp sharp
  apply Nolin.first_square_protects_window eh zp cp
  intro p n np _ small
  let δ := |(p:ℝ)-(critical:ℝ)|
  have nn : 0 ≤ (n:ℝ) := Nat.cast_nonneg _
  have dn : 0 ≤ δ := abs_nonneg _
  have large := Real.one_le_rpow (by exact_mod_cast np : (1:ℝ) ≤ n) (by norm_num : (0:ℝ) ≤ 3/4)
  have bound : δ * (n:ℝ)^(3/4:ℝ) * (4+B) ≤ 1 :=
    (le_div_iff₀ pos).mp (small.trans (min_le_right _ _))
  have near : δ ≤ 1/4 := by
    have d := le_mul_of_one_le_right dn large
    nlinarith only [d,bound,mul_nonneg (dn.trans d) B0]
  have budget : δ * (B * ((n:ℝ)/2)^(3/4:ℝ)) ≤ 1 := by
    have h := Real.rpow_le_rpow (by positivity : 0 ≤ (n:ℝ)/2)
      (half_le_self nn) (by norm_num : (0:ℝ) ≤ 3/4)
    refine (mul_le_mul_of_nonneg_left (mul_le_mul (by linarith : B ≤ 4+B)
      h (by positivity) pos.le) dn).trans ?_
    exact le_trans (by ring_nf; exact le_rfl) bound
  apply (diff p n np near budget ?_).trans
  · have grow : ((n:ℝ)+1)^(3/4:ℝ) ≤ (2:ℝ)^(3/4:ℝ) * (n:ℝ)^(3/4:ℝ) := by
      rw [← Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) nn]
      apply Real.rpow_le_rpow (by positivity) _ (by norm_num)
      linarith only [show (1:ℝ) ≤ n by exact_mod_cast np]
    exact (mul_le_mul_of_nonneg_left grow (mul_nonneg dn Cp.le)).trans_eq (by dsimp [δ]; ring)
  intro q hq x k kp kn
  have less : (Nolin.minority p:ℝ) ≤ critical := by
    rw [Nolin.minority_formula]
    exact sub_le_self _ (abs_nonneg _)
  rw [min_eq_right less,max_eq_left less] at hq
  have close : |(q:ℝ)-(critical:ℝ)| ≤ δ := by
    unfold δ
    rw [← Nolin.minor_dist p,abs_of_nonpos (sub_nonpos.mpr hq.2.le),
      abs_of_nonpos (sub_nonpos.mpr less)]
    linarith only [hq.1]
  apply (Clock.four_prob_le_origin q x k).trans
  apply window k kp
  refine (mul_le_mul close (Real.rpow_le_rpow (Nat.cast_nonneg k)
    (Nat.cast_le.mpr kn) (by norm_num)) (by positivity) dn).trans ?_
  exact small.trans (min_le_left _ _)

#print axioms lower_length_product_of_window
end KiwiLean.R404.Triangular.OrdinaryArms.RectangleBlock
