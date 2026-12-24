import KiwiLean.R404.Dec24ContinuityPencils
import KiwiLean.R404.Dec23GPSQuadPredecessors
/-! Genuine strict pencils of the chart quads used by the physical R404
encoding. There is a simultaneously continuity-determining dense family
for any countable family of crossing reads of external laws. -/
noncomputable section
namespace KiwiLean.R404.GPSQuad
open Set MeasureTheory Filter ContinuityPencil
open scoped ENNReal Topology
variable {Y X I : Type*} [TopologicalSpace Y] [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]

theorem robust_padded_between (q : Quad Y) (s t : Param) (h : s < t) :
    Robust (padded q t) (padded q s) := by
  have m : margin q s < margin q t := by
    simp only [margin,max_eq_right s.2.1.le,max_eq_right t.2.1.le,min_eq_right s.2.2.le,min_eq_right t.2.2.le]
    exact div_lt_div_of_pos_right (mul_lt_mul_of_pos_right h (sub_pos.mpr q.left_lt_right)) (by norm_num)
  refine ⟨?_,?_,?_⟩
  · intro x hx
    have e : (q.chart x).1 = q.left + margin q s := hx.1
    change (q.chart x).1 < q.left + margin q t
    rw [e]; linarith only [m]
  · intro x hx
    have e : (q.chart x).1 = q.right - margin q s := hx.1
    change q.right - margin q t < (q.chart x).1
    rw [e]; exact sub_lt_sub_left m _
  · intro x hx
    apply hx.2.2.trans_lt
    change q.halfWidth + margin q s < q.halfWidth + margin q t
    linarith only [m]

theorem countable_dense_continuity_quads [LocallyCompactSpace Y] [SecondCountableTopology Y] [Countable I]
    (μ : I → ProbabilityMeasure X) (A : I → Quad Y → Set X) (closed : ∀ i q, IsClosed (A i q))
    (gate : ∀ i {q Q : Quad Y}, Robust q Q → A i Q ⊆ interior (A i q)) :
    ∃ d : Set (Quad Y), d.Countable ∧ Dense d ∧ ∀ q ∈ d, ∀ i, (μ i : Measure X) (frontier (A i q)) = 0 := by
  apply countable_dense_common μ A padded padded_zero (fun q => (continuous_padded q).continuousAt)
  intro i q s t h
  rw [(closed i _).closure_eq]
  exact gate i (robust_padded_between q s t h)

#print axioms countable_dense_continuity_quads
end KiwiLean.R404.GPSQuad
