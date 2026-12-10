module

public import KiwiLean.Wave56_7Large
public import KiwiLean.Wave56_7GapExtraction

/-! Instantiation of the analytic bound on the actual Eulerian sequence. -/

@[expose] public section
namespace KiwiLean.Wave56_7

theorem west6_large {j : ℕ} (hj : 125 ≤ j) :
    DistinctNegativeRoots (west6Poly (j+5)) (j+4) := by
  obtain ⟨A,c,hc,hP,hdata⟩ := exists_eulerian_paired (j := j) eulerianCayleyTwoStep
  have en := isEulerRootEnum_eulerRoot (j+4)
  have es := isEulerRootEnum_eulerRoot (j+3)
  have hint : StrictInterlacing (eulerRoot (j+4)) (eulerRoot (j+3)) :=
    ⟨en.strictMono, eulerRoot_interlaces (j+3)⟩
  exact large_roots_from_eulerian_data hj hint en.interior es.zero
    (by positivity : 0 < (((j+4+1).factorial : ℕ) : ℝ)) en.eq_nodal A hc hP hdata

#print axioms west6_large
end KiwiLean.Wave56_7
