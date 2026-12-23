import KiwiLean.S0002.UnrestrictedVariation

/-! Spectral control of the explicit first Fourier ellipse, not a lemma
assuming the comparison function has already been localized. -/
namespace KiwiLean.S0002.Spectral
noncomputable section
open Real MeasureTheory Set Jacobi
open scoped Interval Topology

/-- For every admissible nontrigonometric normal profile the full second
variation is bounded by the very same finite 22-frequency reduced energy. -/
theorem reduced_lower_all_AC (S : Finset ℕ) (hS : ∀m∈S,3≤m) (F A : ℕ→Amplitude)
    (η : ℝ→ℝ) (ha : AbsolutelyContinuousOnInterval η 0 period)
    (hd : MemLp (deriv η) 2 dμ) (ho : Function.Antiperiodic η π) :
    π*reduced S F A ≤ tangential (S.filter fun m ↦ m%2=0) F+
      action (expansion (S.filter fun m ↦ m%2≠0) (fun m ↦ force m (A m))) η (deriv η) := by
  let O := S.filter fun m ↦ m%2≠0
  have odd (m) (h : m∈O) : m%2=1 := by have z := (Finset.mem_filter.mp h).2;omega
  have H := actual_normal_minimum O odd (fun m hm ↦ hS m (Finset.mem_filter.mp hm).1) A η ha hd ho
  have E := (functional_minimum S hS F A).2
  rw [←E]
  exact add_le_add le_rfl H

#print axioms reduced_lower_all_AC

end
end KiwiLean.S0002.Spectral
