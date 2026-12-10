module

public import KiwiLean.Wave32_3SharpLower
public import KiwiLean.Wave32_3Upper
public import KiwiLean.Wave32_3Asymptotic

/-! The sharp asymptotic metric dimension of the Johnson graph on triples.
The finite upper estimate is due to Drera and Spiga. -/
public section
namespace KiwiLean.Wave32_3
open Filter
open scoped Topology

theorem johnson_triples_bounds (n : ℕ) (hn : 6 ≤ n) :
    (8*(n-1)+12)/13 ≤ metricDimension n ∧
      metricDimension n ≤ 8*(n/13)+2*(n%13) := by
  obtain ⟨L,ht,hr,hc⟩ := johnson_triples_upper n hn
  exact ⟨johnson_triples_lower n hn, (metricDimension_le (distanceFamily_iff.mpr ⟨ht,hr⟩)).trans hc⟩

private theorem lower_scaled (n : ℕ) (hn : 6 ≤ n) : 8*(n-1) ≤ 13*metricDimension n := by
  have h := johnson_triples_lower n hn
  omega

theorem johnson_triples_exact_multiples (q : ℕ) (hq : 0 < q) :
    metricDimension (13*q) = 8*q :=
  exact_multiples_of_bounds _ lower_scaled (fun n hn => (johnson_triples_bounds n hn).2) q hq

/-- The Drera–Spiga limit conjecture for J(n,3). -/
theorem johnson_triples_limit :
    Tendsto (fun n : ℕ => (metricDimension n : ℝ)/(n : ℝ)) atTop (𝓝 ((8 : ℝ)/13)) :=
  tendsto_ratio_of_bounds _ lower_scaled (fun n hn => (johnson_triples_bounds n hn).2)

#print axioms johnson_triples_bounds
#print axioms johnson_triples_exact_multiples
#print axioms johnson_triples_limit
end KiwiLean.Wave32_3
