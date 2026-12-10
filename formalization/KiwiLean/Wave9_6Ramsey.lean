module

public import KiwiLean.Wave9_6Upper
public import KiwiLean.Wave9_6Lower
public import Mathlib.Analysis.SpecificLimits.Basic

public section
namespace KiwiLean.Wave9_6
open Filter
open scoped Topology

/-- Every symmetric three-colouring of the complete graph of order N has a
simple cycle of order n with at most two colour changes. -/
@[expose] def ForcesCycle (n N : ℕ) : Prop :=
  ∀ (col : Fin N → Fin N → Fin 3), (∀ x y, col x y = col y x) → HasFewChangeCycle col n

/-- The least forcing order, whenever the set of forcing orders is nonempty. -/
noncomputable def fewChangeRamsey (n : ℕ) : ℕ := sInf {N | ForcesCycle n N}

private theorem forces_mono {n N N' : ℕ} (h : ForcesCycle n N) (le : N ≤ N') :
    ForcesCycle n N' := by
  intro col sym
  let f := Fin.castLEEmb le
  obtain ⟨hn,v,inj,hc⟩ := h (fun x y => col (f x) (f y)) (fun _ _ => sym ..)
  exact ⟨hn,f ∘ v,f.injective.comp inj,hc⟩

/-- The exact published lower inequality and the sharp asymptotic upper
inequality, under the quantitative reduced-walk theorem. -/
theorem odd_ramsey_bounds_of_reduced (h : ReducedWalkTheorem) (ξ : ℝ) (hξ : 0 < ξ) :
    ∃ n₀, ∀ n ≥ n₀, n%2 = 1 →
      (3*n-4)/2 < fewChangeRamsey n ∧ (fewChangeRamsey n : ℝ) ≤ (3/2+ξ)*n := by
  obtain ⟨n₀,upper⟩ := odd_cycle_upper_of_reduced h ξ hξ
  refine ⟨max n₀ 3,?_⟩
  intro n hn odd
  obtain ⟨N,hN,forces⟩ := upper n ((le_max_left ..).trans hn) odd
  have nonempty : ({k | ForcesCycle n k} : Set ℕ).Nonempty := ⟨N,forces⟩
  have least : ForcesCycle n (fewChangeRamsey n) := Nat.sInf_mem nonempty
  refine ⟨?_,(show (fewChangeRamsey n : ℝ) ≤ N by exact_mod_cast
    (Nat.sInf_le (s := {k | ForcesCycle n k}) (m := N) forces)).trans hN⟩
  have n3 : 3 ≤ n := (le_max_right ..).trans hn
  let s := (n-3)/2
  have eq : 2*s+3 = n := by dsimp [s]; omega
  obtain ⟨col,sym,no⟩ := lower_counterexample s
  rw [eq] at no
  by_contra! hl
  exact no (forces_mono least (show fewChangeRamsey n ≤ 3*s+2 by omega) col sym)

/-- Convergence along odd cycle orders, written n = 2s+3. -/
theorem odd_ramsey_limit_of_reduced (h : ReducedWalkTheorem) :
    Tendsto (fun s : ℕ => (fewChangeRamsey (2*s+3) : ℝ)/(2*s+3 : ℕ))
      atTop (𝓝 ((3:ℝ)/2)) := by
  rw [Metric.tendsto_atTop]
  intro ε hε
  obtain ⟨n₀,hb⟩ := odd_ramsey_bounds_of_reduced h (ε/2) (by linarith)
  obtain ⟨b,hb'⟩ := exists_nat_gt (4/ε)
  refine ⟨max n₀ b,?_⟩
  intro s hs
  let n := 2*s+3
  have hn : 0 < n := by dsimp [n]; omega
  have pos : 0 < (n:ℝ) := by exact_mod_cast hn
  have odd : n%2 = 1 := by dsimp [n]; omega
  obtain ⟨lo,hi⟩ := hb n (by dsimp [n]; omega) odd
  have low : 3*n ≤ 2*fewChangeRamsey n+4 := by dsimp [n] at *; omega
  have low' : 3*(n:ℝ) ≤ 2*(fewChangeRamsey n:ℝ)+4 := by exact_mod_cast low
  have nbig : b ≤ n := by dsimp [n]; omega
  have eno : 4 < (n:ℝ)*ε :=
    ((div_lt_iff₀ hε).mp hb').trans_le (mul_le_mul_of_nonneg_right (by exact_mod_cast nbig) hε.le)
  rw [Real.dist_eq,abs_lt]
  change -ε < (fewChangeRamsey n:ℝ)/n-3/2 ∧ (fewChangeRamsey n:ℝ)/n-3/2 < ε
  constructor
  · rw [lt_sub_iff_add_lt,lt_div_iff₀ pos]
    nlinarith only [low',eno]
  · rw [sub_lt_iff_lt_add,div_lt_iff₀ pos]
    nlinarith only [hi,mul_pos hε pos]

#print axioms odd_ramsey_bounds_of_reduced
#print axioms odd_ramsey_limit_of_reduced
end KiwiLean.Wave9_6
