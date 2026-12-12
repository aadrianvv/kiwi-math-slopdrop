import Mathlib.Tactic
import Mathlib.Algebra.Order.Floor.Ring

namespace KiwiLean.P3a
open scoped BigOperators Classical

/-- A finite collection of strict rational inequalities admits a common
positive margin, including when some of the constraints are absent. -/
theorem finite_uniform_rat_margin {ι : Type*} (I : Finset ι) (D : ι → ℚ)
    (hD : ∀ i ∈ I, 0 < D i) : ∃ ε : ℚ, 0 < ε ∧ ∀ i ∈ I, ε ≤ D i := by
  classical
  induction I using Finset.induction_on with
  | empty => exact ⟨1,by norm_num,by simp⟩
  | insert i I hi ih =>
    obtain ⟨ε,hε,hI⟩ := ih (fun j hj => hD j (Finset.mem_insert_of_mem hj))
    refine ⟨min ε (D i),lt_min hε (hD i (Finset.mem_insert_self _ _)),?_⟩
    intro j hj
    rcases Finset.mem_insert.mp hj with rfl | hj
    · exact min_le_right _ _
    · exact (min_le_left _ _).trans (hI j hj)

/-- After fixing a strict continuous ratio, every point in a sufficiently
narrow scaled box has the same controlling axis, despite bounded offsets. -/
theorem robust_scaled_controller {ι σ : Type*} (I : Finset (ι × σ))
    (v : ι → σ → ℕ) (c : ι → σ) (q : σ → ℚ)
    (hstrict : ∀ z ∈ I, q z.2 * v z.1 (c z.1) < q (c z.1) * v z.1 z.2)
    (A : ℕ) :
    ∃ ε : ℚ, 0 < ε ∧ ∃ N : ℕ, ∀ n ≥ N, ∀ x : σ → ℕ,
      (∀ j, (n : ℚ) * (q j - ε) ≤ x j ∧ (x j : ℚ) ≤ n * (q j + ε)) →
      ∀ z ∈ I, v z.1 (c z.1) * x z.2 ≤ v z.1 z.2 * (x (c z.1) - A) := by
  let D (z : ι × σ) : ℚ := q (c z.1) * v z.1 z.2 - q z.2 * v z.1 (c z.1)
  let W (z : ι × σ) : ℚ := (v z.1 (c z.1) : ℚ) + v z.1 z.2 + 1
  obtain ⟨ε,hε,hmin⟩ := finite_uniform_rat_margin I (fun z => D z / (2 * W z))
    (fun z hz => div_pos (sub_pos.mpr (hstrict z hz)) (by dsimp [W]; positivity))
  let N := (⌈(A : ℚ)/ε⌉ : ℤ).toNat
  refine ⟨ε,hε,N,fun n hn x hx z hz => ?_⟩
  have hnC : (↑(⌈(A : ℚ)/ε⌉ : ℤ) : ℚ) ≤ n := by
    exact_mod_cast (Int.self_le_toNat (⌈(A : ℚ)/ε⌉ : ℤ)).trans
      (by exact_mod_cast hn : (↑N : ℤ) ≤ n)
  have hAn : (A : ℚ) ≤ n*ε := (div_le_iff₀ hε).mp ((Int.le_ceil _).trans hnC)
  have hD : ε * (2 * W z) ≤ D z :=
    (le_div_iff₀ (by dsimp [W]; positivity : 0 < 2 * W z)).mp (hmin z hz)
  have hnD := mul_le_mul_of_nonneg_left hD (show (0 : ℚ) ≤ n by positivity)
  have hl := mul_le_mul_of_nonneg_left (hx (c z.1)).1
    (show (0 : ℚ) ≤ v z.1 z.2 by positivity)
  have hu := mul_le_mul_of_nonneg_left (hx z.2).2
    (show (0 : ℚ) ≤ v z.1 (c z.1) by positivity)
  have ha := mul_le_mul_of_nonneg_left hAn (show (0 : ℚ) ≤ v z.1 z.2 by positivity)
  have hp : (0 : ℚ) ≤ (n : ℚ)*ε := by positivity
  have hp₁ : (0 : ℚ) ≤ (n : ℚ)*ε*v z.1 (c z.1) := by positivity
  have hp₂ : (0 : ℚ) ≤ (n : ℚ)*ε*v z.1 z.2 := by positivity
  have he : (v z.1 (c z.1) : ℚ) * x z.2 + (v z.1 z.2 : ℚ)*A ≤
      (v z.1 z.2 : ℚ) * x (c z.1) := by
    dsimp [D,W] at hnD
    linarith only [hnD,hl,hu,ha,hp,hp₁,hp₂]
  have he' : v z.1 (c z.1) * x z.2 + v z.1 z.2 * A ≤
      v z.1 z.2 * x (c z.1) := by exact_mod_cast he
  rwa [Nat.mul_sub_left_distrib, Nat.le_sub_iff_add_le (by omega)]

#print axioms robust_scaled_controller
end KiwiLean.P3a
