import Mathlib.Topology.MetricSpace.Basic

/-! Complete metrization of possibly infinite extended distances without
changing the uniform structure. In particular this also works for the
empty compact family of loops, whose extended Hausdorff distance to a
nonempty family is infinity. -/
noncomputable section
namespace KiwiLean.R404.OrdinaryBoundedMetric
open Filter Set
open scoped ENNReal Uniformity Filter
variable {E : Type*} [EMetricSpace E]

theorem cut_triangle (x y z : E) : min (edist x z) 1 ≤
    min (edist x y) 1 + min (edist y z) 1 := by
  by_cases a : 1 ≤ edist x y
  · rw [min_eq_right a]
    exact (min_le_right _ _).trans (le_add_right (le_refl _))
  by_cases b : 1 ≤ edist y z
  · rw [min_eq_right b]
    exact (min_le_right _ _).trans (le_add_left (le_refl _))
  rw [min_eq_left (le_of_not_ge a),min_eq_left (le_of_not_ge b)]
  exact (min_le_left _ _).trans (edist_triangle _ _ _)

theorem cut_uniformity : 𝓤 E = ⨅ ε > (0:ℝ≥0∞), 𝓟 {p : E × E | min (edist p.1 p.2) 1 < ε} := by
  apply le_antisymm
  · refine le_iInf₂ fun ε ep => Filter.le_principal_iff.mpr ?_
    filter_upwards [uniformity_basis_edist.mem_of_mem ep] with p hp
    exact (min_le_left _ _).trans_lt hp
  · apply uniformity_basis_edist.ge_iff.mpr
    intro ε ep
    refine Filter.mem_iInf_of_mem (min ε 1) (Filter.mem_iInf_of_mem (lt_min ep one_pos) ?_)
    intro p hp
    change min (edist p.1 p.2) 1 < min ε 1 at hp
    rcases min_lt_iff.mp hp with h|h
    · exact h.trans_le (min_le_left _ _)
    · exact (not_lt_of_ge (min_le_right _ _) h).elim

abbrev clippedExtended (E : Type*) [EMetricSpace E] : EMetricSpace E where
  edist x y := min (edist x y) 1
  edist_self x := by simp
  edist_comm x y := by rw [edist_comm]
  edist_triangle := cut_triangle
  eq_of_edist_eq_zero := by
    intro x y h
    apply eq_of_edist_eq_zero
    by_contra ne
    exact (lt_min (pos_of_ne_zero ne) one_pos).ne' h
  toUniformSpace := inferInstance
  uniformity_edist := cut_uniformity

abbrev clippedMetric (E : Type*) [EMetricSpace E] : MetricSpace E :=
  letI : EMetricSpace E := clippedExtended E
  EMetricSpace.toMetricSpace (fun _ _ => lt_top_iff_ne_top.mp ((min_le_right _ _).trans_lt ENNReal.one_lt_top))

#print axioms cut_uniformity
#print axioms clippedMetric
end KiwiLean.R404.OrdinaryBoundedMetric
end
