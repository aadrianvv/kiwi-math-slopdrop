import KiwiLean.R033.ReverseHistoryConvergence
import KiwiLean.R033.ReverseTrialInvariant

/-! Finite-window stationarity suffices for convergence of all the
dyadic histories. The same cut may be used for every subsequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b
open scoped ENNReal Topology MeasureTheory

def FiniteReverseUpdates (F : FBM.{0} (1/2)) (P : ℕ → ProbabilityMeasure ReverseHistory)
    (γ : ∀ m, Measure (ReverseHead m)) (s hi : ℝ) (g : ℕ → ℝ → ℝ) : Prop :=
  ∀ m : ℕ, 0 < m →
    (∀ᵐ u ∂γ m, ∃ d : ℝ, u ∈ remotePrefix m (reverseClock s m) d) ∧
    ∃ w : ℕ → ℝ, Tendsto w atTop atTop ∧ ∀ᶠ n in atTop,
      Nonempty (ReverseObservation F ((P n).map (reverseAt m))
        (reverseClock s m) (g n) (fun y t => y t) (w n)) ∧
      prefixUpdateKernel (γ m) (reverseAccept m (Icc (reverseClock s m-w n) hi) (g n)) ∘ₘ
        (P n : Measure _).map (reverseSplit m) = (P n : Measure _).map (reverseSplit m)

theorem FiniteReverseUpdates.invariant {F : FBM.{0} (1/2)}
    {γ : ∀ m, Measure (ReverseHead m)} [∀ m, IsProbabilityMeasure (γ m)]
    {s hi : ℝ} {f : ℝ → ℝ} (std : StandardReversePrefix γ s hi) (le : s ≤ hi)
    (cf : Continuous f) {P : ℕ → ProbabilityMeasure ReverseHistory}
    {g : ℕ → ℝ → ℝ} (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r))
    (finite : FiniteReverseUpdates F P γ s hi g) : ReverseLimitInvariant P γ hi f := by
  intro k mono μ weak
  apply reverseInvariant_of_positive
  intro m hm
  obtain ⟨small,w,large,h⟩ := finite m hm
  obtain ⟨N,hn⟩ := eventually_atTop.1 (mono.tendsto_atTop.eventually h)
  have shift : Tendsto (fun n => N+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id
  let G : ProbabilityMeasure (ReverseHead m) := ⟨γ m,inferInstance⟩
  refine reverse_trial_invariant F (γ:=G) (s:=reverseClock s m) (hi:=hi) (f:=f)
    (g:=g ∘ k ∘ (fun n => N+n)) (fun r => (mono.tendsto_atTop.comp shift).eventually (agree r))
    small (weak.comp shift) (w:=w ∘ k ∘ (fun n => N+n))
    ((large.comp mono.tendsto_atTop).comp shift)
    (Eventually.of_forall (fun n => (hn (N+n) (Nat.le_add_right ..)).1))
    (fun n => (hn (N+n) (Nat.le_add_right ..)).2) ?_
  intro i
  have pos := exp_pos (reverseClock s m)
  have wide := reverseClock_wide le hm
  have lp : 0 ≤ hi - reverseClock s m :=
    sub_nonneg.mpr (exp_le_exp.mp (by linarith only [pos,wide]))
  have h := reverse_proposal_boundary pos wide (Nat.cast_nonneg i) lp (std.law hm)
    (γ:=γ m) (read:=id) (MeasurePreserving.id _) (ae_of_all _ (fun _ _ => rfl)) cf
    ((μ : Measure _).map (reverseSplit m))
  rw [log_exp,add_sub_cancel] at h
  exact h

#print axioms FiniteReverseUpdates.invariant
end KiwiLean.R033
