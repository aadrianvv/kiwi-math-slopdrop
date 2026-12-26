import KiwiLean.R033.PhysicalTerminalFour
import KiwiLean.R033.PhysicalShellLaw

/-! Symmetric exponentially decaying barrier perturbations cost
only a length-independent factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem four_wall_price {L η : ℝ} (lp : 0 ≤ L) (hp : 0 < η) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (_ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (_noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (h : ℕ), 2 ≤ h →
      let P := Measure.pi (fun _ : Fin 3 => W)
      P.real (symmetricFourEvent F h L η) ≤ C * P.real (symmetricFourEvent F h 0 η) := by
  obtain ⟨K,_,price⟩ := physical_shell_comparison
  let e := fun j : ℕ => L * (exp (-η))^j
  have ep (j) : 0 ≤ e j := mul_nonneg lp (pow_nonneg (exp_pos _).le _)
  have es : Summable e := (summable_geometric_of_lt_one (exp_pos _).le
    (exp_lt_one_iff.mpr (neg_lt_zero.mpr hp))).mul_left L
  refine ⟨exp (K * ∑' j, e j),exp_pos _,?_⟩
  intro F W _ ind noise h h2 P
  let R := (h:ℝ)+2
  let S := Icc (log 2) (log R)
  let f := fun t => L * exp (-η * min (t-log 2) (log R-t))
  have rp : 0 < R := by unfold R; positivity
  have two : (0:ℝ) < 2 := by norm_num
  have ne : S.Nonempty := nonempty_Icc.mpr (log_le_log two (by unfold R; simp))
  have band (x) (hx : x ∈ S) : 2 ≤ exp x ∧ exp x ≤ R := by
    exact ⟨(log_le_iff_le_exp two).mp hx.1,(le_log_iff_exp_le rp).mp hx.2⟩
  have cf : Continuous f := by unfold f; fun_prop
  unfold symmetricFourEvent
  simp only [zero_mul]
  refine price F W ind noise h2 S ne band f (fun _ => 0) cf continuous_const
    (fun _ _ => le_rfl) (log 2) (log R) e ep es ?_
  intro x hx
  have a := mul_le_mul_of_nonneg_left (zone_wall_upper hp.le (log 2) x) lp
  have b := mul_le_mul_of_nonneg_left (zone_wall_upper hp.le (log R) x) lp
  rw [abs_of_nonneg (sub_nonneg.mpr hx.1)] at a
  rw [abs_of_nonpos (sub_nonpos.mpr hx.2),neg_sub] at b
  unfold f
  rw [zero_add]
  rcases le_total (x-log 2) (log R-x) with h|h
  · rw [min_eq_left h]
    exact a.trans (le_add_of_nonneg_right (ep _))
  rw [min_eq_right h]
  exact b.trans (le_add_of_nonneg_left (ep _))

#print axioms four_wall_price
end KiwiLean.R033
