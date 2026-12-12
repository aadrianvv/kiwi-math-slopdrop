module

public import KiwiLean.P1aSupport.P1aPairLimit
public import KiwiLean.P1aSupport.P1aExchange

@[expose] public section

namespace KiwiLean.P1a
open Filter Set
open scoped Topology RealInnerProductSpace BigOperators

/-- Balanced quadratic allocations are sufficient for the geometric
partition proof. This route does not require continuous balanced
power-diagram weights; it uses only continuity of the finite optimizer,
and the two-cycle exchange bound to construct the limiting hyperplanes. -/
theorem partition_of_balanced_objectives
    {V P C : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
    [DecidableEq V] [Fintype P] [Nonempty P] [DecidableEq P] [Fintype C] [DecidableEq C]
    (X : Finset V) (col : V→C) (hGP : InGeneralPosition X)
    (d k : ℕ) (hd : 0<d) (hdk : d≤k)
    (hcard : Fintype.card (Point X)=Fintype.card P*k)
    (v : ℕ→P→V) (τ : ℕ→ℝ) (hτ : ∀ n,0<τ n)
    (hτ0 : Tendsto τ atTop (𝓝 0)) (hsep : ∀ n l m, l≠m → 1≤‖v n l-v n m‖)
    (hcap : ∀ n l,(d:ℝ)≤cappedMass (colorMass (fun x : Point X => col x.val)
      ((balancedOptimizer k hcard (τ n) (hτ n) (fun l (x : Point X) => ⟪v n l,x.val⟫)).val l))) :
    ∃ assign : Point X → P,
      (∀ l,(assignedCell assign l).card=k ∧ d≤((assignedCell assign l).image col).card) ∧
      ∀ l m : P, l≠m →
        Disjoint (convexHull ℝ (assignedCell assign l : Set V))
          (convexHull ℝ (assignedCell assign m : Set V)) := by
  let score (n : ℕ) (l : P) (x : Point X) : ℝ := ⟪v n l,x.val⟫
  let opt (n : ℕ) := balancedOptimizer k hcard (τ n) (hτ n) (score n)
  apply partition_of_approximate_pair_order X col hGP d k hd hdk (fun n => (opt n).val)
    (fun _ => 0) (fun n => 8*τ n)
    (fun n => (opt n).property.1) (fun n => (opt n).property.2.1)
    (fun l => by simpa only [(opt _).property.2.2] using tendsto_const_nhds)
    tendsto_const_nhds (by simpa only [mul_zero] using tendsto_const_nhds.mul hτ0)
    (fun n l => by simpa only [add_zero] using hcap n l)
  intro l m hlm
  let u (n : ℕ) := v n l-v n m
  have hn (n : ℕ) : 0<‖u n‖ := lt_of_lt_of_le zero_lt_one (hsep n l m hlm)
  refine ⟨fun n => (‖u n‖⁻¹ : ℝ) • u n,fun n => by simp [norm_smul,(hn n).ne'],?_⟩
  intro n x y hx hy
  have H := balanced_two_cycle_bound (τ n) (hτ n).le (score n) (opt n).val (opt n).property
    (balancedOptimizer_max k hcard (τ n) (hτ n) (score n)) l m x y hlm hx hy
  have hA : ⟪u n,y.val⟫-⟪u n,x.val⟫≤8*τ n := by
    simp only [u,inner_sub_left]
    dsimp [score] at H
    linarith
  simp only [real_inner_smul_left,←div_eq_inv_mul]
  have hB := (div_le_div_iff_of_pos_right (hn n)).mpr hA
  have hC : (8*τ n)/‖u n‖≤8*τ n :=
    div_le_self (mul_nonneg (by norm_num) (hτ n).le) (hsep n l m hlm)
  linarith [show (⟪u n,y.val⟫-⟪u n,x.val⟫)/‖u n‖ =
    ⟪u n,y.val⟫/‖u n‖-⟪u n,x.val⟫/‖u n‖ from sub_div _ _ _]

#print axioms partition_of_balanced_objectives
end KiwiLean.P1a
