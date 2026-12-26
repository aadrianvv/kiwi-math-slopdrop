import KiwiLean.S0009.CentralComparison

/-! Uniform bound on the largest endpoint atom without Stirling.
Summing comparable probabilities over a one-sided central window
gives the inverse square-root factor. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0009
open Set Filter Real MeasureTheory
open scoped Topology

namespace Coin

lemma endpoint_sum (P : Coin) (n s : ℕ) {g : ℕ → ℤ} (e : Function.Injective g) :
    (∑ i ∈ Finset.range s, P.endpoint n (g i)) ≤ 1 := by
  let A (i : ℕ) := duration n ∩ {w | tip w = g i}
  have D : Set.PairwiseDisjoint (↑(Finset.range s)) A := by
    intro i _ j _ h
    apply Set.disjoint_left.mpr
    intro w wi wj
    exact h (e ((show tip w = g i from wi.2).symm.trans wj.2))
  have U (i : ℕ) : A i ⊆ duration n := inter_subset_left
  have B : (⋃ i ∈ Finset.range s, A i) ⊆ duration n :=
    iUnion₂_subset fun i _ => U i
  have M := (measureReal_mono (μ := P.law) B (P.finite (duration_stop _))).trans
    (P.stop_real (duration_stop _))
  rwa [measureReal_biUnion_finset D (fun _ _ => word_meas _)
    (fun i _ => P.finite ((duration_stop _).subset (U i)))] at M

namespace Regular
variable {P : Coin} {θ : ℝ} (R : P.Regular θ)
include R

lemma neighbours {n : ℕ} (p : 128 ≤ √n) (z : ℤ) :
    ∃ g : ℕ → ℤ, Function.Injective g ∧ ∀ i : ℕ, (i:ℝ) ≤ √n →
      P.endpoint n z ≤ exp 768 * P.endpoint n (g i) := by
  have H : 0 < √n := by linarith
  have B (i : ℕ) (u : (i:ℝ) ≤ √n) : exp (i*(768/√n)) ≤ exp 768 := by
    rw [exp_le_exp,←mul_div_assoc,div_le_iff₀ H]
    linarith
  rcases le_total (z:ℝ) (n*θ) with q|q
  · refine ⟨fun i => z+2*i,fun _ _ f => by dsimp only at f;omega,fun i hi => ?_⟩
    exact (R.forward_n p z i (by linarith)).trans
      (mul_le_mul_of_nonneg_right (B i hi) (P.endpoint_nn _ _))
  refine ⟨fun i => z-2*i,fun _ _ f => by dsimp only at f;omega,fun i hi => ?_⟩
  exact (R.backward_n p z i (by linarith)).trans
    (mul_le_mul_of_nonneg_right (B i hi) (P.endpoint_nn _ _))

lemma atom_upper {n : ℕ} (p : 128 ≤ √n) (z : ℤ) : P.endpoint n z ≤ exp 768 / √n := by
  obtain ⟨g,e,H⟩ := R.neighbours p z
  let s := ⌊√n⌋₊+1
  have E : √n ≤ s := by unfold s;rw [Nat.cast_add,Nat.cast_one];exact (Nat.lt_floor_add_one _).le
  have G (i : ℕ) (hi : i ∈ Finset.range s) : (i:ℝ) ≤ √n :=
    (Nat.cast_le.mpr (Nat.le_of_lt_succ (Finset.mem_range.mp hi))).trans
      (Nat.floor_le (sqrt_nonneg _))
  have T := Finset.sum_le_sum (s := Finset.range s) fun i hi => H i (G i hi)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,←Finset.mul_sum] at T
  rw [le_div_iff₀ (by linarith : 0 < √n),mul_comm]
  exact ((mul_le_mul_of_nonneg_right E (P.endpoint_nn _ _)).trans T).trans
    (mul_le_of_le_one_right (exp_pos _).le (P.endpoint_sum n s e))

end Regular
end Coin
end KiwiLean.S0009
