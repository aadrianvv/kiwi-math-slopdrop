import KiwiLean.S0003.LexLattice
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Topology.Algebra.InfiniteSum.Real

/-! Exponential tails of arbitrary finite subsets of the lattice. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.S0003
open Set Filter Real
open scoped Topology
namespace Arrangement

variable {d : ℕ} {a : ℝ}

def weight (a : ℝ) (i : Label d) := exp (-a * ∑ k, |(i k : ℝ)|)

lemma weight_nonneg (a : ℝ) (i : Label d) : 0 ≤ weight a i := (exp_pos _).le

lemma int_geometric (h : 0 < a) : Summable (fun i : ℤ => exp (-a * |(i:ℝ)|)) := by
  apply summable_int_iff_summable_nat_and_neg.mpr
  constructor <;> simpa [abs_of_nonneg, mul_comm (-a)] using
    Real.summable_exp_nat_mul_iff.mpr (neg_lt_zero.mpr h)

lemma label_geometric (d : ℕ) (h : 0 < a) : Summable (weight (d := d) a) := by
  let f := fun i : ℤ => exp (-a * |(i:ℝ)|)
  have s : Summable f := int_geometric h
  have n (i : ℤ) : 0 ≤ f i := (exp_pos _).le
  have P : Summable (fun i : Fin d → ℤ => ∏ k, f (i k)) := by
    refine summable_of_sum_le (c := (∑' i, f i)^d)
      (fun i => Finset.prod_nonneg (fun _ _ => n _)) (fun u => ?_)
    let r (k : Fin d) := u.image (fun i => i k)
    have H : u ⊆ Fintype.piFinset r := by
      intro i hi
      exact Fintype.mem_piFinset.mpr fun k => Finset.mem_image_of_mem _ hi
    refine (Finset.sum_le_sum_of_subset_of_nonneg H
      (fun i _ _ => Finset.prod_nonneg (fun _ _ => n _))).trans ?_
    rw [←Finset.prod_univ_sum r (fun _ => f)]
    calc
      _ ≤ ∏ _k : Fin d, (∑' i, f i) := Finset.prod_le_prod₀
        (fun _ _ => Finset.sum_nonneg fun _ _ => n _) (fun k _ =>
          s.sum_le_tsum (r k) (fun i _ => n i))
      _ = _ := by simp
  have K := ofLex.summable_iff.mpr P
  refine K.congr fun i => ?_
  unfold weight
  rw [Finset.mul_sum,Real.exp_sum]
  rfl

theorem label_tail (d : ℕ) (h : 0 < a) {ε : ℝ} (p : 0 < ε) :
    ∃ t : Finset (Label d), (∀ i ∈ t, i < 0) ∧ ∀ u : Finset (Label d), Disjoint u t →
      (∀ i ∈ u, i < 0) → (∑ i ∈ u, weight a i) ≤ ε := by
  classical
  have H := label_geometric d h
  let B := ∑' i : Label d, weight a i
  have J : ∀ᶠ t : Finset (Label d) in atTop, B - ε < ∑ i ∈ t, weight a i :=
    H.hasSum.eventually (lt_mem_nhds (sub_lt_self B p))
  obtain ⟨t,ht⟩ := J.exists
  refine ⟨t.filter (· < 0),fun i hi => (Finset.mem_filter.mp hi).2,?_⟩
  intro u e k
  have r : Disjoint u t := Finset.disjoint_left.mpr fun i hi g =>
    Finset.disjoint_left.mp e hi (Finset.mem_filter.mpr ⟨g,k i hi⟩)
  have R : ∑ i ∈ u ∪ t, weight a i ≤ B := H.sum_le_tsum _ (fun i _ => weight_nonneg _ i)
  rw [Finset.sum_union r] at R
  linarith

end Arrangement
end KiwiLean.S0003
