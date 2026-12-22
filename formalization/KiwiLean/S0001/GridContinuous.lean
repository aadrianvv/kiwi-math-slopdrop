import KiwiLean.S0001.GridStationary
import KiwiLean.S0001.KernelGrid
import KiwiLean.S0001.CutHeatStochastic
import KiwiLean.S0001.MeetingGridLimit

open scoped BigOperators Matrix Matrix.Norms.Operator NNReal Topology
open Matrix NormedSpace MeasureTheory
namespace KiwiLean.S0001.Grid
open KernelCompare
noncomputable section
variable {X : Type*} [Fintype X] [DecidableEq X]

/-- At equally spaced sample times, powers of the one-step observation
matrix agree with the exact continuous-time kernel. -/
lemma kernel_power_grid (P : Matrix X X ℝ) (s : ℝ) (j : ℕ) :
    (kernel P s)^j = kernel P ((j:ℝ)*s) := by
  induction j with
  | zero => simp [kernel]
  | succ j ih =>
    rw [pow_succ, ih, ← kernel_add]
    push_cast
    congr 1
    ring

/-- A stationary finite chain whose mean-one target-supported observable has
integrated excess autocorrelation at most T/2 hits the target by T with
probability at least 1/2. All quantities are the actual finite-generator
semigroups, under any positive uniformization rate. -/
theorem stationary_killed_collision (P : X → X → ℝ) (B : Finset X) (w Z : X → ℝ)
    (C : ℝ → ℝ) (r T : ℝ) (hr : 0 < r) (hT : 0 < T)
    (hP : ∀ x z, 0 ≤ P x z) (hs : ∀ x, ∑ z, P x z=1)
    (hw : ∀ x, 0 ≤ w x) (hm : ∑ x, w x=1) (hinv : ∀ z, ∑ x, w x*P x z=w z)
    (_hZ : ∀ x, 0 ≤ Z x) (hoff : ∀ x ∉ B, Z x=0) (hmean : ∑ x, w x*Z x=1)
    (hC : Continuous C) (hC0 : ∀ t ≥ 0, 0 ≤ C t)
    (hint : (∫ t in (0:ℝ)..T, C t) ≤ T/2)
    (hc : ∀ t ≥ 0, ∑ x, w x * (Z x * (kernel (Matrix.of P) (r*t) *ᵥ Z) x) = 1+C t) :
    (∑ x, w x * (kernel (UniformizedSemigroup.killedMatrix P B) (r*T) *ᵥ SetSeries.alive B) x) ≤ 1/2 := by
  apply stationary_survival_of_grid_bound C T _ hT hC (hC0 0 le_rfl) hint
  intro n hn
  have hnR : 0 < (n:ℝ) := by exact_mod_cast hn
  let d : ℝ := T/(n:ℝ)
  have hd : 0 < d := div_pos hT hnR
  let s : ℝ≥0 := ⟨r*d,(mul_pos hr hd).le⟩
  let K := kernel (Matrix.of P) s
  let E : ℕ → ℝ := fun j => C ((j:ℝ)*d)
  have hK := Cut.poisson_heat_stochastic (Matrix.of P) w hP hs hinv s
  have hE (j : ℕ) : 0 ≤ E j := hC0 _ (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hcor (j : ℕ) : weighted w (fun x => Z x * (K^j *ᵥ Z) x) = 1+E j := by
    change weighted w (fun x => Z x * ((kernel (Matrix.of P) (r*d))^j *ᵥ Z) x) = _
    rw [kernel_power_grid, show (j:ℝ)*(r*d) = r*((j:ℝ)*d) by ring]
    exact hc _ (mul_nonneg (Nat.cast_nonneg _) hd.le)
  have hfinite := miss_bound_of_correlations K w Z B E hK.1 hK.2.1 hK.2.2 hw hm hmean hoff hE hcor n
  have htime : (n:ℝ)*(s:ℝ) = r*T := by
    change (n:ℝ)*(r*(T/n)) = r*T
    field_simp [hnR.ne']
  have hbound (x : X) :
      (kernel (UniformizedSemigroup.killedMatrix P B) (r*T) *ᵥ SetSeries.alive B) x ≤
        miss K B n x := by
    rw [← htime]
    exact KernelGrid.killed_le_grid_miss P B hP hs s n x
  have hweight := weighted_mono w hw hbound
  have hprod := mul_le_mul_of_nonneg_left hweight (by positivity : 0 ≤ 4*(n:ℝ)^2)
  apply hprod.trans
  simpa only [E, Nat.cast_zero, zero_mul] using hfinite

end
end KiwiLean.S0001.Grid

#print axioms KiwiLean.S0001.Grid.stationary_killed_collision
