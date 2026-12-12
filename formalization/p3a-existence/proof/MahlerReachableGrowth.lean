import MahlerFiniteKernel
import MahlerSubsequenceGrowth

namespace KiwiLean.P3a
open PowerSeries Polynomial
open scoped BigOperators Classical

/-- Each reachable state represents a fixed injective arithmetic
subsequence of the initial characteristic series. -/
theorem reachable_state_subsequence {β : ℕ} (hβ : 0 < β) (G : ℤ⟦X⟧) (K M P : ℤ[X])
    (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ.ne' G)
    (hP : MahlerReachable β K M P) :
    ∃ k a : ℕ, 0 < k ∧ ∀ n, coeff n ((P:ℤ⟦X⟧)*G) =
      coeff (k*n+a) ((M:ℤ⟦X⟧)*G) := by
  induction hP with
  | start => exact ⟨1,0,by omega,by simp⟩
  | step hQ j hj ih =>
    obtain ⟨k,a,hk,he⟩ := ih
    refine ⟨k*β,k*j+a,Nat.mul_pos hk hβ,fun n => ?_⟩
    rw [←mahler_state_step_identity β hβ G K _ hG j hj, coeff_digitSection,he]
    congr 1
    ring

/-- All states of an actual eventual representation series have the
same radial upper growth exponent as the original series. -/
theorem normalized_mahler_state_radial_bound {ι : Type*} [Fintype ι] [Nonempty ι]
    (w : ι → ℕ) (hw : ∀ i, 0 < w i) (A : Set ℕ) (hA : 0 ∈ A)
    (N c : ℕ) (hc : 0 < c) (hcount : ∀ n ≥ N, repCount w A n = c)
    {β : ℕ} (hβ : 0 < β) (G : ℤ⟦X⟧) (K M P : ℤ[X])
    (hG : G=(K:ℤ⟦X⟧)*PowerSeries.expand β hβ.ne' G)
    (hM : characteristicSeries A = (M:ℤ⟦X⟧)*G) (hP : MahlerReachable β K M P) :
    ∃ r C : ℝ, 0 ≤ r ∧ r < 1 ∧ ∀ z : ℂ, r ≤ ‖z‖ → ‖z‖ < 1 →
      (1-‖z‖)*‖evalAbsSeries ((P:ℤ⟦X⟧)*G) z‖^(Fintype.card ι) ≤ C := by
  obtain ⟨r,hr0,hr1,hRad⟩ := positive_radial_power_bounds w hw A hA N c hc hcount
  obtain ⟨k,a,hk,hSub⟩ := reachable_state_subsequence hβ G K M P hG hP
  rw [←hM] at hSub
  exact arithmetic_subsequence_radial_bound A _ k a _ hk hSub r _ hr0 hr1 (fun s hs hs' => (hRad s hs hs').2)

#print axioms normalized_mahler_state_radial_bound
end KiwiLean.P3a
