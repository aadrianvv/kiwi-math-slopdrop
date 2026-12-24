import KiwiLean.P5e.VisitTail
import KiwiLean.P5e.CombineCounts
import KiwiLean.P5e.Lineage

/-! A logarithmic multiplicity bound for charging time cells to spatial
squares at the final scale. This is simultaneous over all squares. -/
namespace KiwiLean.P5e.Visits
open Real MeasureTheory Filter
open scoped ENNReal Topology
noncomputable section

theorem PlanarLaw.eventual_charge {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsProbabilityMeasure μ] {X : Ω → ℝ → Plane} (H : PlanarLaw X μ)
    {R : ℕ} (hR : 1 < R) :
    ∃ C : ℝ, 0 < C ∧ ∀ᵐ ω ∂μ, ∀ᶠ n : ℕ in atTop, ∀ p : Plane,
      ((occupied (R^n) p (X ω)).card:ℝ) ≤ C*(n:ℝ)^2 := by
  let C := coefficient 1 * (1+log (R:ℝ))^2
  have hp : (0:ℝ) < coefficient 1 := by
    have := drop_pos
    unfold coefficient
    positivity
  have hlog : 0 < log (R:ℝ) := log_pos (by exact_mod_cast hR)
  have hc : 0 < C := by unfold C; positivity
  let U (n : ℕ) := {ω | ∃ p : Plane, coefficient 1 * (1 + log ((R^n:ℕ):ℝ))^2 <
      ((occupied (R^n) p (X ω)).card:ℝ)}
  have he (n : ℕ) : μ.real (U n) ≤ (4*exp 1+1) * ((R:ℝ)⁻¹)^n := by
    have h := square_visits H (R := R^n) (show 1 ≤ 1 by decide) (Nat.pow_pos (by omega) (n := n))
    simpa only [U,pow_one,Nat.cast_pow,inv_pow,div_eq_mul_inv] using h
  have hsum : (∑' n, μ (U n)) ≠ ⊤ := by
    have hu (n : ℕ) : μ (U n) ≤ ENNReal.ofReal ((4*exp 1+1) * ((R:ℝ)⁻¹)^n) := by
      have hw := ENNReal.ofReal_le_ofReal (he n)
      rwa [measureReal_def,ENNReal.ofReal_toReal (measure_ne_top μ _)] at hw
    refine ne_top_of_le_ne_top ?_ (ENNReal.tsum_le_tsum hu)
    have hR' : (1:ℝ) < R := by exact_mod_cast hR
    have hg := (summable_geometric_of_lt_one (show 0 ≤ (R:ℝ)⁻¹ by positivity)
      (inv_lt_one_of_one_lt₀ hR')).mul_left (4*exp 1+1)
    rw [← ENNReal.ofReal_tsum_of_nonneg (fun _ ↦ by positivity) hg]
    exact ENNReal.ofReal_ne_top
  refine ⟨C,hc,?_⟩
  filter_upwards [ae_eventually_notMem hsum] with ω hw
  filter_upwards [hw,eventually_ge_atTop (1:ℕ)] with n hn hₙ
  intro p
  refine (le_of_not_gt (fun hp => hn ⟨p,hp⟩)).trans ?_
  have h₁ : (1:ℝ) ≤ n := by exact_mod_cast hₙ
  rw [Nat.cast_pow,log_pow]
  unfold C
  have hb : 1 + (n:ℝ)*log (R:ℝ) ≤ (1+log (R:ℝ)) * n := by linarith
  refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hb 2) hp.le).trans_eq ?_
  ring

#print axioms PlanarLaw.eventual_charge
end
end KiwiLean.P5e.Visits
