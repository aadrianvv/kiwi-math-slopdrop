import KiwiLean.R404.TriangularClockWindow

/-!
# Critical mass controls for an inductive near-critical comparison

The elementary direction from the alternating clock already forces
a uniform positive lower bound at the critical exponent. In the other direction
only the critical order comparison is used, at p = 1/2.
-/

namespace KiwiLean.R404.Triangular.Clock

open KiwiLean.R398.Arm MeasureTheory Set Real Filter
open scoped Topology
noncomputable section

variable {T : ℝ → Set Site} {C d b A : ℝ}

theorem DiskInput.lower_box (disk : DiskInput T C d) :
    ∃ c > 0, ∀ᶠ k : ℕ in atTop, c ≤ boxMass critical k * (k:ℝ)^(5/4:ℝ) := by
  let c := ((d/(2:ℝ)^(5/4:ℝ))/2)/(4:ℝ)^(5/4:ℝ)
  have dp := disk.positive
  have cp : 0 < c := by unfold c; positivity
  have lim : Tendsto (fun k : ℕ => 4*(k:ℝ)) atTop atTop :=
    (tendsto_const_mul_atTop_of_pos (by norm_num : (0:ℝ)<4)).mpr tendsto_natCast_atTop_atTop
  refine ⟨c,cp,?_⟩
  filter_upwards [eventually_ge_atTop (1:ℕ),lim.eventually disk.control] with k hk h
  have kp : 0 < (k:ℝ) := by positivity
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (clock_le_box hk)
    (Real.rpow_nonneg kp.le _))
  unfold c
  rw [div_le_iff₀ (by positivity),fourArm_eq (by
    linarith only [show (1:ℝ) ≤ k by exact_mod_cast hk]),mul_assoc,mul_comm _ ((4:ℝ)^_),
    ← Real.mul_rpow (by norm_num : (0:ℝ)≤4) kp.le]
  exact h.2.1

theorem CriticalOrder.uniform (order : CriticalOrder b A) (disk : DiskInput T C d) :
    ∃ K : ℝ, 1 ≤ K ∧ ∀ k : ℕ, 1 ≤ k → 2*boxMass critical k ≤ K * (k:ℝ)^(-(5/4:ℝ)) := by
  obtain ⟨L,_,large⟩ := order.upper disk
  obtain ⟨N,hN⟩ := eventually_atTop.1 large
  let K := max 1 (max (2*L) (2*(N:ℝ)^(5/4:ℝ)))
  refine ⟨K,le_max_left _ _,?_⟩
  intro k hk
  have kp : 0 < (k:ℝ) := by positivity
  have pos := Real.rpow_pos_of_pos kp (5/4:ℝ)
  rw [Real.rpow_neg kp.le,← div_eq_mul_inv,le_div_iff₀ pos,mul_assoc]
  rcases le_total N k with nk|kn
  · exact (mul_le_mul_of_nonneg_left (hN k nk) (by norm_num)).trans
      ((le_max_left _ _).trans (le_max_right _ _))
  have small := mul_le_of_le_one_left pos.le (show boxMass critical k ≤ 1 from measureReal_le_one)
  have high := small.trans (Real.rpow_le_rpow kp.le (show (k:ℝ) ≤ N by exact_mod_cast kn)
    (by norm_num))
  exact (mul_le_mul_of_nonneg_left high (by norm_num)).trans
    ((le_max_right _ _).trans (le_max_right _ _))

end
end KiwiLean.R404.Triangular.Clock
