import KiwiLean.R033.WindowHistoryGood
import KiwiLean.R033.WindowHistoryStationary
import KiwiLean.R033.ReversePrefixDecay
import KiwiLean.R033.FiniteReverseConvergence

/-! Stationarity on each clipped window passes to the whole half line.
Each cut fits eventually, even along an arbitrary subsequence. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal MeasureTheory Topology

variable {F : FBM.{0} (1/2)} {P : ℕ → ProbabilityMeasure ReverseHistory}
    {s C M : ℝ} {l : ℕ → ℝ} {K : ℕ → ℕ} {g : ℕ → ℝ → ℝ}

theorem WindowTilt.invariant (p : WindowTilt F P s l K g M)
    (cn : 0 ≤ C) (bound : WindowHeightBound F C) {f : ℝ → ℝ}
    (cf : Continuous f) (agree : ∀ r : ℝ, ∀ᶠ n in atTop, EqOn (g n) f (Ici r)) :
    ReverseLimitInvariant P (reverseProposals F s) s f := by
  intro k mono μ weak
  apply reverseInvariant_of_positive
  intro m hm
  let a := reverseClock s m
  let G : ProbabilityMeasure (ReverseHead m) := ⟨reverseProposals F s m,inferInstance⟩
  let w := fun n => a-l n
  have large : Tendsto w atTop atTop := by
    refine tendsto_atTop.2 fun b => ?_
    filter_upwards [p.grow.eventually_le_atBot (a-b)] with i hi
    exact le_sub_comm.mp hi
  obtain ⟨N,hn⟩ := eventually_atTop.1 (mono.tendsto_atTop.eventually
    (p.stationary m hm))
  have shift : Tendsto (fun n => N+n) atTop atTop :=
    tendsto_atTop_mono (fun n => Nat.le_add_left n N) tendsto_id
  have std := reverseProposals_standard F s
  have small := std.remote F le_rfl hm
  let obsOf := fun ρ q W => ∃ n, ρ = P n ∧ q = g n ∧ W = w n
  refine reverse_trial_invariant_of_gap (γ:=G) (s:=a) (hi:=s) (f:=f) obsOf ?_
    (g:=g ∘ k ∘ (fun n => N+n)) (fun r => (mono.tendsto_atTop.comp shift).eventually (agree r))
    small (weak.comp shift) (w:=w ∘ k ∘ (fun n => N+n))
    ((large.comp mono.tendsto_atTop).comp shift)
    (Eventually.of_forall (fun n => ⟨k (N+n),rfl,rfl,rfl⟩)) ?_ ?_
  · intro ε ep
    obtain ⟨R,rp,gap⟩ := WindowTilt.gap p.pos cn bound ep
    refine ⟨R,rp,?_⟩
    rintro _ _ _ big ⟨i,rfl,rfl,rfl⟩
    simp only [w,sub_sub_cancel]
    exact gap p i m big
  · intro n
    simp only [Function.comp_apply,w,sub_sub_cancel]
    exact hn (N+n) (Nat.le_add_right ..)
  intro i
  have pos := exp_pos (reverseClock s m)
  have wide := reverseClock_wide (le_refl s) hm
  have lp : 0 ≤ s - reverseClock s m :=
    sub_nonneg.mpr (exp_le_exp.mp (by linarith only [pos,wide]))
  have h := reverse_proposal_boundary pos wide (Nat.cast_nonneg i) lp (std.law hm)
    (γ:=reverseProposals F s m) (read:=id) (MeasurePreserving.id _) (ae_of_all _ (fun _ _ => rfl)) cf
    ((μ : Measure _).map (reverseSplit m))
  rw [log_exp,add_sub_cancel] at h
  exact h

#print axioms WindowTilt.invariant
end KiwiLean.R033
