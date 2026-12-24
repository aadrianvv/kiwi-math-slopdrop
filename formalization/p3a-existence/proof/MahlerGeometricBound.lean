import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Topology.Algebra.Order.LiminfLimsup
import Mathlib.Tactic

namespace KiwiLean.P3a
open Filter

/-- A nonzero radial state obeying a scalar recurrence cannot have a
limiting multiplier larger than its geometric upper growth rate. -/
theorem geometric_multiplier_le_growth (u a : ℕ → ℝ) (A ρ C : ℝ)
    (hρ : 0 < ρ) (hC : 0 < C) (hlim : Tendsto a atTop (nhds A))
    (hu : ∀ᶠ n in atTop, 0 < u n)
    (hrec : ∀ᶠ n in atTop, u (n+1) = a n * u n)
    (hb : ∀ᶠ n in atTop, u n ≤ C * ρ^n) :
    A ≤ ρ := by
  by_contra! hA
  let σ := (A+ρ)/2
  have hσA : σ < A := by dsimp [σ]; linarith
  have hρσ : ρ < σ := by dsimp [σ]; linarith
  have ha : ∀ᶠ n in atTop, σ ≤ a n :=
    (hlim.eventually (lt_mem_nhds hσA)).mono fun _ h => le_of_lt h
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hu.and (hrec.and (hb.and ha)))
  have ht (n : ℕ) : u N * σ ^ n ≤ u (N+n) := by
    induction n with
    | zero => simp
    | succ n ih =>
      have ⟨hpos,hrel,_,hσn⟩ := hN (N+n) (Nat.le_add_right _ _)
      calc
        _ = σ * (u N * σ^n) := by rw [pow_succ]; ring
        _ ≤ σ * u (N+n) := mul_le_mul_of_nonneg_left ih (hρ.trans hρσ).le
        _ ≤ a (N+n) * u (N+n) := mul_le_mul_of_nonneg_right hσn hpos.le
        _ = u (N+(n+1)) := hrel.symm
  have hUN := (hN N le_rfl).1
  obtain ⟨n,hn⟩ := pow_unbounded_of_one_lt (C*ρ^N/u N)
    (show 1 < σ/ρ by rw [lt_div_iff₀ hρ,one_mul]; exact hρσ)
  rw [div_pow] at hn
  have hn' := (lt_div_iff₀ (pow_pos hρ n)).mp hn
  have hstrict : C*ρ^(N+n) < u N * σ^n := by
    rw [pow_add]
    calc
      _ = ((C*ρ^N/u N)*ρ^n)*u N := by field_simp
      _ < σ^n*u N := mul_lt_mul_of_pos_right hn' hUN
      _ = _ := mul_comm _ _
  exact (not_lt_of_ge ((ht n).trans (hN (N+n) (Nat.le_add_right _ _)).2.2.1)) hstrict

#print axioms geometric_multiplier_le_growth
end KiwiLean.P3a
