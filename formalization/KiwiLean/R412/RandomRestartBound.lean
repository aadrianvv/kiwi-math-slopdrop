import KiwiLean.R412.RandomRestartStep

/-!
# R412: the cost and success bound over all restarted clock trials

The fixed dual budget rules out reaching the last step without a
successful object or a failed random draw, even when every trial's
data is chosen adaptively from the current point.
-/

set_option autoImplicit false
namespace KiwiLean.R412.Adaptive.ExactLP.TrialKernel
open PrivateGrid

variable {Ω T : Type*} {m n b C : ℕ} {K : TrialKernel Ω T m}
    {P : Point m → Prop} {lp : Point m → Point m} {w : Point m}
    {ok : Point m → T → Prop} (H : K.Sound P lp w ok n b C)

include H

theorem Sound.run_spec {s : Progress T m} {u : Fin (outer m K.A) → Ω}
    (hs : K.run u = some s) :
    P s.x ∧ Precision s.x (solutionBits m n b K.A) ∧ s.charge ≤ (total m K.A+1)*C ∧
    ∃ t, s.found = some t ∧ ok s.x t := by
  have he : K.InRange P w ok n b C s (outer m K.A) :=
    evolve_spec (R := K.InRange P w ok n b C) (f := K.step) H.start_ok
      (fun _ _ hj hr => H.step_ok hr hj) le_rfl hs
  have ht := (H.log.oracle.bounded s.x he.pos.feasible)
  refine ⟨he.pos.feasible,precision ht he.pos.encoded,he.bill,?_⟩
  cases h : s.found with
  | none =>
    have hb := he.active h
    linarith [sq_nonnegative s.x w,outer_budget m H.log.bound]
  | some t => exact ⟨t,rfl,he.done t h⟩

theorem Sound.run_failure [Fintype Ω] [Nonempty Ω] {p : ℝ} (hp : 0 ≤ p)
    (hr : ∀ x, P x → prob (fun u => K.draw x u = none) ≤ p) :
    prob (fun u => K.run u = none) ≤ (outer m K.A:ℝ)*p :=
  evolve_failure (f := K.step) (R := K.InRange P w ok n b C) H.start_ok
    (fun _ _ hj hs => H.step_ok hs hj) hp
    (fun _ _ hj hs => (H.failure hs hj).trans (hr _ hs.pos.feasible)) le_rfl

#print axioms Sound.run_spec
#print axioms Sound.run_failure
end KiwiLean.R412.Adaptive.ExactLP.TrialKernel
