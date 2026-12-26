import Mathlib.Algebra.BigOperators.Field
import Mathlib.Analysis.SpecialFunctions.Pow.Real

/-! Exact optimization of the split of unit mass between
separated targets of prescribed capacities. The minimum need
not be attained by any local probability law. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Green

variable {ι : Type*} [Fintype ι]

structure Split (ι : Type*) [Fintype ι] where
  p : ι → ℝ
  nn : ∀ i, 0 ≤ p i
  sum : ∑ i, p i = 1

lemma Split.squares (s : Split ι) : (∑ i, s.p i ^ 2) ≤ 1 := by
  refine le_trans (Finset.sum_le_sum fun i _ => ?_) s.sum.le
  have E : s.p i ≤ 1 := (Finset.single_le_sum (f := s.p)
    (fun j _ => s.nn j) (Finset.mem_univ _)).trans s.sum.le
  exact pow_le_of_le_one (s.nn _) E (by decide)

def selfCost (s : Split ι) (f : ι → ℝ) := ∑ i, s.p i ^ 2 * f i

variable [Nonempty ι] (C : ι → ℝ) (p : ∀ i, 0 < C i)

include p

lemma sum_pos : 0 < ∑ i, C i :=
  Finset.sum_pos (fun i _ => p i) Finset.univ_nonempty

def optimum (p : ∀ i, 0 < C i) : Split ι where
  p i := C i / ∑ j, C j
  nn i := (div_pos (p i) (sum_pos C p)).le
  sum := by rw [←Finset.sum_div,div_self (sum_pos C p).ne']

lemma split_minimum (s : Split ι) :
    1 / (∑ i, C i) ≤ selfCost s (fun i => 1/C i) := by
  let T := ∑ i, C i
  have t : 0 < T := sum_pos C p
  have H (i : ι) : 0 ≤ s.p i^2 * (1/C i) - 2*s.p i/T + C i/T^2 := by
    have e : s.p i^2 * (1/C i) - 2*s.p i/T + C i/T^2 =
        (s.p i-C i/T)^2 / C i := by
      have := p i
      field_simp
      ring
    rw [e]
    exact div_nonneg (sq_nonneg _) (p i).le
  have K := Finset.sum_nonneg (s := Finset.univ) (fun i _ => H i)
  rw [Finset.sum_add_distrib,Finset.sum_sub_distrib,←Finset.sum_div,←Finset.sum_div,
    ←Finset.mul_sum,s.sum,mul_one] at K
  change 0 ≤ selfCost s (fun i => 1/C i) - 2/T + T/T^2 at K
  rw [show T/T^2 = 1/T by field_simp] at K
  rw [show 2/T = 2*(1/T) by ring] at K
  change 1/T ≤ _
  linarith

lemma optimum_cost : selfCost (optimum C p) (fun i => 1/C i) = 1/(∑ i, C i) := by
  let T := ∑ i, C i
  have t : 0 < T := sum_pos C p
  have E (i : ι) : (optimum C p).p i ^2 * (1/C i) = C i / T^2 := by
    change (C i / T)^2 * (1/C i) = _
    have := p i
    field_simp
  unfold selfCost
  simp_rw [E]
  rw [←Finset.sum_div]
  change T/T^2 = 1/T
  field_simp

theorem split_identity :
    IsLeast (range (fun s : Split ι => selfCost s (fun i => 1/C i))) (1/(∑ i, C i)) := by
  refine ⟨⟨_,optimum_cost C p⟩,?_⟩
  rintro _ ⟨s,rfl⟩
  exact split_minimum C p s

end Green
end KiwiLean.S0003
