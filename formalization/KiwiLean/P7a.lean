import KiwiLean.P7a.Fixed
import KiwiLean.P7a.Minimum
import KiwiLean.P7a.Rates
import KiwiLean.P7a.GrowingLimit
import KiwiLean.P7a.UpperGrowing

/-! # The Erdős–Rothschild book problem at a linear edge deficit

For a graph with every edge in a triangle, its booksize is the largest
edge codegree. The minimum over graphs with more than n²/4 - cn edges
is `gamma n c`. The two inequalities in `fixed_bounds` also sandwich the
version with at least n²/4 - cn edges. -/
namespace KiwiLean.P7a
open Filter Topology

/-- Equation (1), with the precise square-root correction and an additive
constant uniform over all sufficiently large orders, and its limiting ratio.
The constraints in `Optimal` encode the minimum over positive integer pairs. -/
theorem fixed_deficit {c : ℝ} (hc : 0 < c) :
    ∃ (q : ℝ) (k : ℕ), Optimal c q ∧ 3 ≤ k ∧ (k:ℝ)*q ≤ 1 ∧ 1 < ((k:ℝ)+1)*q ∧
      (∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n : ℕ in atTop,
        |gamma n c - (q*n/2 - correction c q k * Real.sqrt n)| ≤ C) ∧
      Tendsto (fun n : ℕ => gamma n c / n) atTop (𝓝 (q/2)) := by
  obtain ⟨q,o⟩ := exists_optimal c
  obtain ⟨k,hk,hkq,hnq⟩ := exists_index o
  obtain ⟨C,hC,h⟩ := fixed_bounds hc o hk hkq hnq
  have est : ∀ᶠ n : ℕ in atTop,
      |gamma n c - (q*n/2 - correction c q k * Real.sqrt n)| ≤ C := by
    filter_upwards [h] with n hn
    have least := gamma_min (fun b hb => hn.2 b hb.weak) hn.1
    have hi := least.2 hn.1
    have lo := hn.2 _ (Attains.weak least.1)
    exact abs_le.mpr ⟨by linarith only [lo], by linarith only [hi]⟩
  exact ⟨q,k,o,hk,hkq,hnq,⟨C,hC,est⟩,linear_rate (g := fun n => gamma n c) est⟩

/-- Equation (2). For f tending to infinity, f³/n² → 0 is equivalent to
f = o(n^(2/3)). -/
theorem growing_deficit {f : ℕ → ℝ} (hf : Tendsto f atTop atTop)
    (hg : Tendsto (fun n => f n ^ 3 / (n:ℝ)^2) atTop (𝓝 0)) :
    Tendsto (fun n => gamma n (f n) / ((n:ℝ)/(2*Real.sqrt (2*f n)))) atTop (𝓝 1) := by
  apply growing_rate (g := fun n => gamma n (f n)) hf
  intro ε he
  filter_upwards [growing_lower hf hg he, upper_growing hf hg he] with n lo hi
  have least := gamma_min lo hi
  exact ⟨lo _ least.1, least.2 hi⟩

#print axioms exists_optimal
#print axioms fixed_bounds
#print axioms gamma_min
#print axioms fixed_deficit
#print axioms growing_deficit
end KiwiLean.P7a
