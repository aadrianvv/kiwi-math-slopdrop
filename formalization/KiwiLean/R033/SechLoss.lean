import KiwiLean.R033.SechRate
import KiwiLean.R033.ReverseGaussianLaw

/-! Stationarity alone makes the survival loss over a fixed extra interval decrease with the elapsed time. Shift the common endpoint to zero. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open KiwiLean.P4b.Gauss
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff


theorem sech_loss (G : PathLaw stationary) {s t h : ℝ} (sp : 0 ≤ s)
    (st : s ≤ t) (hp : 0 ≤ h) :
    let p := survival G.samples G.μ
    p t - p (t+h) ≤ p s - p (s+h) := by
  intro p
  let E := fun u v => below G.X (Icc (-u) v) 0
  have loss (u : ℝ) (up : 0 ≤ u) :
      p u - p (u+h) = G.μ.real (E u 0 \ E u h) := by
    have m : MeasurableSet (E u h) := by
      let S := {w : C(ℝ,ℝ) | ∀ t ∈ Icc (-u) h, w t ≤ 0}
      have closed : IsClosed S := by
        simp only [S,ofPred_forall]
        exact isClosed_iInter fun _ => isClosed_iInter fun _ =>
          isClosed_le (by fun_prop) continuous_const
      exact G.path_meas closed.measurableSet
    have sub : E u h ⊆ E u 0 := fun _ hz r hr => hz r ⟨hr.1,hr.2.trans hp⟩
    rw [measureReal_sdiff sub m]
    have a := sech_shift G (-u) up
    have b := sech_shift G (-u) (add_nonneg up hp)
    rw [neg_add_cancel] at a
    rw [neg_add_cancel_left] at b
    exact (congrArg₂ (· - ·) a b).symm
  rw [loss t (sp.trans st),loss s sp]
  refine measureReal_mono ?_
  rintro z ⟨hz,hn⟩
  refine ⟨fun r hr => hz r ⟨(neg_le_neg st).trans hr.1,hr.2⟩,?_⟩
  intro small
  apply hn
  intro r hr
  rcases le_total r 0 with l|l
  · exact hz r ⟨hr.1,l⟩
  exact small r ⟨(neg_nonpos.mpr sp).trans l,hr.2⟩

theorem sech_loss_sum (G : PathLaw stationary) (k : ℕ) {t h : ℝ} (hp : 0 ≤ h)
    (time : (k : ℝ)*h ≤ t) :
    let p := survival G.samples G.μ
    ((k:ℝ)+1) * (p t - p (t+h)) ≤ p (t-k*h) - p (t+h) := by
  intro p
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.cast_succ] at time ⊢
    have h1 := ih (by linarith)
    have h2 := sech_loss G (sub_nonneg.mpr time)
      (sub_le_self t (mul_nonneg (by positivity) hp)) hp
    dsimp only at h2
    rw [show t-((k:ℝ)+1)*h+h = t-k*h by ring] at h2
    unfold p at *
    linarith

#print axioms sech_loss_sum
end KiwiLean.R033
