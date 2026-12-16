import KiwiLean.R404.TriangularDyadic
import KiwiLean.R404.DyadicLocalBound

/-! R404 §5: connect the genuine triangular dyadic shell probabilities to
the analytic geometric sum. This proves (10) with a precise scale R=2^N,
conditional on reservoir inputs and the local truncated moment estimates. -/

noncomputable section

open MeasureTheory Set Finset
open scoped ENNReal Real

namespace KiwiLean.R404.Triangular

/-- Equation (10) from (9) for the actual triangular site law. In the
lookup indexed from the top radius, k=0 is a zero placeholder and the
last shell is a separate summand with no minimum cutoff. -/
theorem eq10_of_triangular_shell_bounds (p : Set.Icc (0 : ℝ) 1) (N j n : ℕ)
    (hn : 2 ≤ n) {δ D C Ctop : ℝ} (hδ : 0 < δ)
    (hvol : δ * (((2:ℝ)^N) ^ volumeExponent) ≤ (n : ℝ))
    (hD : 0 ≤ D) (gap : 0 < volumeExponent * D - (armExponent + volumeExponent * (1+j)))
    (hC : 0 ≤ C)
    (small : ∀ i ∈ range N, let r := (2 : ℝ)^i
      |diff j (shellMass p r) n| ≤ C * r ^ (-(armExponent + volumeExponent * (1+j))) *
        min 1 ((r ^ volumeExponent / (n : ℝ)) ^ D))
    (large : |diff j (lastShellMass p ((2 : ℝ)^N)) n| ≤
      Ctop * ((2 : ℝ)^N) ^ (-(armExponent + volumeExponent * (1+j)))) :
    |diff j (pointMass p) n| ≤
      (C / δ ^ D * (1 - (1 / 2 : ℝ) ^
        (volumeExponent * D - (armExponent + volumeExponent * (1+j))))⁻¹ + Ctop) *
        ((2 : ℝ)^N) ^ (-(armExponent + volumeExponent * (1+j))) := by
  let F (i : ℕ) := diff j (shellMass p ((2 : ℝ)^i)) n
  let beginFromTop (k : ℕ) := if k = 0 then 0 else F (N-k)
  have he : (∑ k ∈ range (N+1), beginFromTop k) = ∑ i ∈ range N, F i := by
    rw [sum_range_succ']
    simp only [beginFromTop, Nat.add_eq_zero_iff, Nat.one_ne_zero, and_false, ite_false, ite_true, add_zero]
    rw [← sum_range_reflect]
    apply sum_congr rfl
    intro k hk
    have hk' := Finset.mem_range.mp hk
    congr 1
    omega
  have hdecomp : diff j (pointMass p) n =
      (∑ k ∈ range (N+1), beginFromTop k) + diff j (lastShellMass p ((2 : ℝ)^N)) n := by
    rw [he]
    exact diff_pointMass_eq_sum_shells p N j n hn
  refine eq10_of_eq9 j (N+1) (by positivity) hδ hvol hD gap hC beginFromTop
    (diff j (lastShellMass p ((2 : ℝ)^N)) n) (diff j (pointMass p) n) hdecomp ?_ large
  intro k hk
  by_cases hk0 : k = 0
  · subst k
    simp only [beginFromTop, ite_true, abs_zero]
    positivity
  have hN : k ≤ N := by
    have := Finset.mem_range.mp hk
    omega
  have hi : N-k ∈ range N := by
    apply Finset.mem_range.mpr
    omega
  have hpow : (2 : ℝ) ^ (N-k) = (2 : ℝ)^N * (1 / 2 : ℝ)^k := by
    rw [pow_sub₀ _ (by norm_num) hN, div_pow, one_pow, one_div]
  simpa only [beginFromTop, hk0, ite_false, F, hpow] using small (N-k) hi

/-- Actual triangular local bound (10) from the geometric reservoir and
truncated-moment inputs on its own shells, without assuming (9). -/
theorem triangular_eq10_of_reservoir_inputs (p : Set.Icc (0 : ℝ) 1) (N j k n : ℕ)
    (hn : 2 ≤ n) {δ D κ η c s₀ Cmass Cbad S : ℝ}
    (hδ : 0 < δ) (hvol : δ * (((2:ℝ)^N) ^ volumeExponent) ≤ (n : ℝ))
    (hD : 0 ≤ D) (gap : 0 < volumeExponent * D - (armExponent + volumeExponent * (1+j)))
    (hκ : 0 < κ) (hη : 0 < η) (hc : 0 < c)
    (h₁ : 0 ≤ Cmass) (h₂ : 0 ≤ Cbad) (hS : 0 ≤ S) (hk : D * ((j+2 : ℕ) : ℝ) ≤ k)
    (smallInputs : ∀ i ∈ range N, FiniteReservoirInputs (siteLaw p)
      (radialShell clusterRadius ((2 : ℝ)^i)) clusterVolume ((2 : ℝ)^i)
      armExponent volumeExponent κ η c s₀ Cmass Cbad)
    (moments : ∀ i ∈ range N, let r := (2 : ℝ)^i
      (∫ ω, truncatedVolume (2*r) ω ^ k ∂siteLaw p) ≤
        S * r ^ (-armExponent) * (r ^ volumeExponent) ^ k)
    (lastInput : CountableReservoirInputs (PhaseIntegralGap κ) (siteLaw p)
      (terminalShell clusterRadius ((2 : ℝ)^N)) clusterVolume ((2 : ℝ)^N)
      armExponent volumeExponent η c s₀ Cmass Cbad) :
    let γ := reservoirRate κ η c
    let E := reservoirPrefactor κ η c s₀ Cmass Cbad
    let U := fourierConstant volumeExponent γ j * E
    let W := fourierConstant volumeExponent γ (j+1) * E
    |diff j (pointMass p) n| ≤
      (shellConstant j U W S / δ ^ D * (1 - (1 / 2 : ℝ) ^
        (volumeExponent * D - (armExponent + volumeExponent * (1+j))))⁻¹ + U) *
        ((2 : ℝ)^N) ^ (-(armExponent + volumeExponent * (1+j))) := by
  let γ := reservoirRate κ η c
  let E := reservoirPrefactor κ η c s₀ Cmass Cbad
  have hE : 0 ≤ E := reservoirPrefactor_nonneg h₁ h₂
  have hγ : 0 < γ := reservoirRate_pos hκ hη hc
  have hU : 0 ≤ fourierConstant volumeExponent γ j * E :=
    mul_nonneg (fourierConstant_pos (by norm_num [volumeExponent]) hγ j).le hE
  have hC : 0 ≤ shellConstant j (fourierConstant volumeExponent γ j * E)
      (fourierConstant volumeExponent γ (j+1) * E) S :=
    hU.trans (le_max_left _ _)
  refine eq10_of_triangular_shell_bounds p N j n hn hδ hvol hD gap hC ?_ ?_
  · intro i hi
    exact triangular_shell_eq9_of_reservoir_inputs j k n (by positivity) hκ hη hc
      (by omega) h₁ h₂ hS hD hk (smallInputs i hi) (moments i hi)
  · exact triangular_last_shell_diff_bound j n (by positivity) hκ hη hc h₁ h₂ lastInput

#print axioms eq10_of_triangular_shell_bounds
#print axioms triangular_eq10_of_reservoir_inputs

end KiwiLean.R404.Triangular
