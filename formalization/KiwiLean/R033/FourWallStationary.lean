import KiwiLean.R033.WindowStationaryComparison
import KiwiLean.R033.CenteredStationaryLower

/-! Compare the actual four-wall event to the fourth power of
stationary persistence, with uniform constants. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem four_wall_stationary_upper (G : PathLaw stationary) :
    ∃ C : ℝ, 0 < C ∧ ∀ (F : FBM.{0} (1/2)) (W : Measure (DyadicWorld F))
    [IsProbabilityMeasure W] (_ind : iIndepFun (fun (i : ℕ) (z : DyadicWorld F) => z i) W)
    (_noise : ∀ i : ℕ, MeasurePreserving (fun w : DyadicWorld F => (w i).1) W (F.μ.prod F.μ))
    (η : ℝ) (n : ℕ), 4 ≤ n →
      (Measure.pi (fun _ : Fin 3 => W)).real (symmetricFourEvent F (terminalCut n) 0 η) ≤
        C * (survival G.samples G.μ (log (terminalScale n)-log 2))^4 := by
  obtain ⟨c,cp,upper⟩ := window_stationary_comparison G
  refine ⟨(c^4)⁻¹,by positivity,?_⟩
  intro F W _ ind noise η n hn
  let R := terminalScale n
  let S := Icc (log 2) (log R)
  have h2 : 2 ≤ terminalCut n := by unfold terminalCut; omega
  have two : (0:ℝ) < 2 := by norm_num
  have wide : 2*2 ≤ R := by
    have hh : (2:ℝ) ≤ terminalCut n := by exact_mod_cast h2
    unfold R terminalScale
    linarith
  have lt := log_le_log two (show 2 ≤ R by linarith)
  obtain ⟨Q,law⟩ := physical_common_wall_law F W ind noise (terminalCut n)
  have wall := (law S (nonempty_Icc.mpr lt) (fun _ => 0) continuous_const).2
  have bound := pow_le_pow_left₀ (mul_nonneg cp.le measureReal_nonneg)
    (upper two wide Q).1 4
  rw [mul_pow] at bound
  unfold symmetricFourEvent
  simp only [zero_mul]
  exact wall.trans_le ((le_inv_mul_iff₀ (pow_pos cp 4)).mpr bound)

#print axioms four_wall_stationary_upper
end KiwiLean.R033
