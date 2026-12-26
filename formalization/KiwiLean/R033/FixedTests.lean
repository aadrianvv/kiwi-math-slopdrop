import KiwiLean.R033.PolynomialEndpointCluster

/-! Compact tests approximable in conditional probability by fixed
cylinders inherit convergence, including after a further intersection. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal NNReal Topology MeasureTheory ProbabilityTheory symmDiff

theorem limit_by_fixed_tests {X : Type} [MeasurableSpace X] (W : ℕ → Measure X)
    [∀ n, IsFiniteMeasure (W n)] (A B : ℕ → Set X)
    (approx : ∀ ε : ℝ, 0 < ε → ∃ (E : Set X) (p : ℝ),
      Tendsto (fun n => (W n).real (A n ∩ E)) atTop (𝓝 p) ∧
      ∀ᶠ n in atTop, (W n).real (B n ∆ E) < ε) :
    ∃ p : ℝ, Tendsto (fun n => (W n).real (A n ∩ B n)) atTop (𝓝 p) := by
  apply cauchySeq_tendsto_of_complete
  apply Metric.cauchySeq_iff.mpr
  intro ε ep
  have hp : 0 < ε/4 := by positivity
  obtain ⟨E,p,lim,small⟩ := approx (ε/4) hp
  have near : ∀ᶠ n in atTop, dist ((W n).real (A n ∩ B n)) p < ε/2 := by
    filter_upwards [small,Metric.tendsto_nhds.mp lim _ hp] with n hn close
    have right : A n ∩ B n ⊆ (B n ∆ E) ∪ (A n ∩ E) := by
      intro x hx
      by_cases h : x ∈ E
      · exact Or.inr ⟨hx.1,h⟩
      exact Or.inl (Or.inl ⟨hx.2,h⟩)
    have left : A n ∩ E ⊆ (B n ∆ E) ∪ (A n ∩ B n) := by
      intro x hx
      by_cases h : x ∈ B n
      · exact Or.inr ⟨hx.1,h⟩
      exact Or.inl (Or.inr ⟨hx.2,h⟩)
    have diff : dist ((W n).real (A n ∩ B n)) ((W n).real (A n ∩ E)) ≤
        (W n).real (B n ∆ E) := by
      rw [Real.dist_eq,abs_sub_le_iff]
      exact ⟨sub_le_iff_le_add.mpr ((measureReal_mono right).trans (measureReal_union_le ..)),
        sub_le_iff_le_add.mpr ((measureReal_mono left).trans (measureReal_union_le ..))⟩
    exact (dist_triangle _ _ p).trans_lt ((add_lt_add (diff.trans_lt hn) close).trans_le
      (by linarith))
  obtain ⟨N,hN⟩ := eventually_atTop.1 near
  refine ⟨N,fun i hi j hj => ?_⟩
  exact (dist_triangle_right _ _ p).trans_lt
    ((add_lt_add (hN i hi) (hN j hj)).trans_le (by linarith))

#print axioms limit_by_fixed_tests
end KiwiLean.R033
