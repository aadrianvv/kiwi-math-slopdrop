import KiwiLean.R411.CentralOrders
import KiwiLean.R411.CentralShort
import KiwiLean.R411.NearMiddle

/-! # One admissible endpoint witness for both interior estimates

The split here follows (6), (9)–(11) and §6. The chosen test is
independent of the first node and of the location of the interior
point. This compares the formulas themselves. Applying them to an
arbitrary stationary extremizer is a separate interpolation problem.
-/

noncomputable section
namespace KiwiLean.R411
open Spline

/-- Where the sharper bounds are used, compare for all possible first
nodes beyond the cutoff. The coarser estimates in (6) require no node. -/
def BeatsInterior (n k : ℕ) (v : ℝ) : Prop :=
  if n ≤ 16 ∨ k ≤ 37 then Four.coarse n k < v
  else if n-k ≤ 49 then
    Central.bound n k < v ∧
    ∀ t : ℝ, NearLarge.scale n k * NearLarge.cutoff n k < t →
      NearLarge.nodalTerm n k t + NearLarge.residualTerm n k < v
  else Central.bound n k < v ∧
    ∀ t : ℝ, NearMiddle.t₀ n k < t → NearMiddle.near n k t < v

def endpointRatio (n k : ℕ) (f : ℝ → ℝ) :=
  |iteratedDeriv k f 0| /
    iteratedDeriv k (fun x => (Polynomial.Chebyshev.T ℝ n).eval x) 1

/-- The order comparisons outside §7, plus every order from seven
through sixteen by four-knot splines. -/
theorem order_comparison {n k : ℕ} (hk : 3 ≤ k) (hr : k+4 ≤ n)
    (range : n ≤ 16 ∨ 256 ≤ n ∨ (50 ≤ k ∧ 50 ≤ n-k)) :
    ∃ f : ℝ → ℝ, Admissible n f ∧ BeatsInterior n k (endpointRatio n k f) := by
  by_cases low : n ≤ 16
  · obtain ⟨f,hf,all⟩ := Four.all_low_orders (by omega : 7 ≤ n) low
    refine ⟨f,admissible_of_test hf,?_⟩
    rw [BeatsInterior,ite_eq_left (Or.inl low)]
    exact all k hk hr
  by_cases small : k ≤ 37
  · obtain ⟨f,hf,coarse⟩ := small_orders_coarse (by omega : 256 ≤ n) hk small
    refine ⟨f,hf,?_⟩
    rw [BeatsInterior,ite_eq_left (Or.inr small)]
    exact coarse
  have large : ¬(n ≤ 16 ∨ k ≤ 37) := by omega
  by_cases short : n-k ≤ 49
  · have hn : 256 ≤ n := by omega
    have hl : 4 ≤ n-k := by omega
    obtain ⟨f,hf,lb⟩ := large_orders_rational hn hl short
    refine ⟨f,hf,?_⟩
    rw [BeatsInterior,ite_eq_right large,ite_eq_left short]
    refine ⟨?_,fun _ ht => (NearLarge.sum_lt_test hn hl short ht).trans_le lb⟩
    by_cases h : n-k ≤ 25
    · exact (Central.short_rational hn hl h).trans_le lb
    · exact (Central.large_rational hn (by omega) short).trans_le lb
  have long : 50 ≤ n-k := by omega
  by_cases mid : 50 ≤ k
  · obtain ⟨f,hf,lb⟩ := middle_orders_strong mid long
    refine ⟨f,hf,?_⟩
    rw [BeatsInterior,ite_eq_right large,ite_eq_right short]
    exact ⟨(Central.middle_strong mid long).trans_le lb,
      fun _ ht => (NearMiddle.middle mid long ht).trans_le lb⟩
  have hn : 256 ≤ n := by omega
  have lo : 38 ≤ k := by omega
  have hi : k ≤ 49 := by omega
  obtain ⟨f,hf,lb⟩ := small_orders_exponential hn hk hi
  refine ⟨f,hf,?_⟩
  rw [BeatsInterior,ite_eq_right large,ite_eq_right short]
  exact ⟨(Central.small hn lo hi).trans lb,
    fun _ ht => (NearMiddle.small lo (by omega) ht long).trans lb⟩

#print axioms order_comparison
end KiwiLean.R411
