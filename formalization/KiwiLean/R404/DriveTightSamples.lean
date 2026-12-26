import KiwiLean.R404.DriveEqui

/-! Select the countable family of modulus tests by a summable
allocation. Each field uses finitely many of the tests, including
each fixed one eventually. -/
namespace KiwiLean.R404.Triangular.Drive
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Cardy Set MeasureTheory Filter Real
open scoped Topology Classical
noncomputable section

local notation "crit" => siteLaw critical

theorem tight_samples {U : ℕ → Set Site} {ε : ℕ → ℝ} {K A M b : ℝ}
    (P : ∀ n, ChartPlan (U n) (ε n) K A M b) (fin : ∀ n, (U n).Finite)
    (ap : 0 ≤ A) (ep : ∀ n, 0 < ε n) (tiny : Tendsto (fun n => mesh (ε n)) atTop (𝓝 0))
    {η : ℝ} (p : 0 < η) :
    ∃ E : ℕ → Set Config, (∀ n, MeasurableSet (E n)) ∧ (∀ n, (crit).real (E n) ≤ η) ∧
      ∀ l : ℕ → ℕ, Tendsto l atTop atTop → ∀ ω : ℕ → Config, (∀ n, ω n ∉ E (l n)) →
        ∀ T : ℝ, Calm T (fun n => (P (l n)).stopped (ω n)) := by
  let cost := fun k : ℕ => η/2^(k+1)
  let tol := fun k : ℕ => 1/((k:ℝ)+1)
  have pick (k) : ∃ (δ : ℝ) (N : ℕ), 0 < δ ∧
      ∀ n ≥ N, (crit).real (bad (P n).toPlan k (tol k) δ) < cost k := by
    obtain ⟨δ,dp,e⟩ := modulus (fun n => (P n).toPlan) fin ap ep tiny k
      (show 0 < tol k by unfold tol;positivity) (show 0 < cost k by unfold cost;positivity)
    obtain ⟨N,h⟩ := eventually_atTop.mp e
    exact ⟨δ,N,dp,h⟩
  choose δ N dp affordable using pick
  let D := fun n k => if N k ≤ n then bad (P n).toPlan k (tol k) (δ k) else ∅
  let E := fun n => ⋃ i : Fin n, D n i
  refine ⟨E,?_,?_,?_⟩
  · intro n
    apply MeasurableSet.iUnion
    intro i
    unfold D
    split
    · exact Polygon.bad_measurable _ (fin n) _ _ _
    exact MeasurableSet.empty
  · intro n
    apply (measureReal_iUnion_fintype_le (fun i : Fin n => D n i)).trans
    apply le_trans _ (split_price p.le n)
    apply Finset.sum_le_sum
    intro i _
    unfold D
    split
    next h => exact (affordable i n h).le
    rw [measureReal_empty]
    positivity
  intro l hl ω good T
  refine ⟨fun n => (P (l n)).stopped_zero (ω n),?_⟩
  intro h hp
  obtain ⟨k,large⟩ := exists_nat_gt (max T (1/h))
  obtain ⟨tk,hk⟩ := max_lt_iff.mp large
  have sm : tol k ≤ h := by
    unfold tol
    rw [div_le_iff₀ (by positivity)]
    linarith only [hp,(div_lt_iff₀ hp).mp hk]
  refine ⟨δ k,dp k,?_⟩
  filter_upwards [hl.eventually (eventually_gt_atTop k),
    hl.eventually (eventually_ge_atTop (N k))] with n kn nk
  have quiet : ω n ∉ bad (P (l n)).toPlan k (tol k) (δ k) := by
    intro mem
    apply good n
    apply mem_iUnion.mpr
    refine ⟨⟨k,kn⟩,?_⟩
    change ω n ∈ D (l n) k
    unfold D
    rwa [ite_eq_left nk]
  intro x hx y hy d
  exact ((P (l n)).stopped_osc (ω n) tk.le quiet x hx y hy d).trans sm

#print axioms tight_samples

end
end KiwiLean.R404.Triangular.Drive
