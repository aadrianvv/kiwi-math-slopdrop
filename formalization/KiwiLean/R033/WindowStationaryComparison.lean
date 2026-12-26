import KiwiLean.R033.WindowGridUpper
import KiwiLean.R033.WindowExcision
import KiwiLean.R033.ContinuumMargin

/-! Uniform two-sided comparison between continuum finite-window
survival and stationary persistence at the logarithmic horizon. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

open KiwiLean.P4b.Gauss

theorem window_stationary_comparison (G : PathLaw stationary) :
    ∃ c : ℝ, 0 < c ∧ ∀ {a b : ℝ}, 0 < a → 2*a ≤ b →
      ∀ Q : PathLaw (windowKernel a b),
        let T := log b - log a
        let p := Q.μ.real (below Q.X (Icc (log a) (log b)) 0)
        c * p ≤ survival G.samples G.μ T ∧ survival G.samples G.μ T ≤ p := by
  obtain ⟨c,cp,upper⟩ := window_grid_upper G
  refine ⟨c,cp,?_⟩
  intro a b ap wide Q T p
  have ab : a < b := by linarith
  have bp := ap.trans ab
  have lt := log_le_log ap ab.le
  have tp : 0 ≤ T := sub_nonneg.mpr lt
  have span : log a + T = log b := add_sub_cancel ..
  have low := window_interval_lower G ap.le ab Q (log a) tp
  rw [span] at low
  refine ⟨?_,low⟩
  let S := Icc (log a) (log b)
  let : Nonempty S := (Set.nonempty_Icc.mpr lt).to_subtype
  obtain ⟨z,hz⟩ := TopologicalSpace.exists_dense_seq S
  let t := fun i => (z i : ℝ)
  have band (i) : a ≤ exp (t i) ∧ exp (t i) ≤ b :=
    ⟨(log_le_iff_le_exp ap).mp (z i).2.1,(le_log_iff_exp_le bp).mp (z i).2.2⟩
  have H := upper ap wide Q t band
  have eq : below G.X S 0 = {w | ∀ i, G.X (t i) w ≤ 0} := by
    ext w
    constructor
    · exact fun g i => g _ (z i).2
    intro g x hx
    exact hz.induction_on (p:=fun v => G.X v w ≤ 0) ⟨x,hx⟩
      (isClosed_le ((G.cont w).comp continuous_subtype_val) continuous_const) g
  rw [←sech_shift G (log a) tp,span]
  change c * Q.μ.real (below Q.X S 0) ≤ G.μ.real (below G.X S 0)
  rw [eq,below_in_dense_tests Q S z hz 0 continuous_const]
  exact H

#print axioms window_stationary_comparison
end KiwiLean.R033
