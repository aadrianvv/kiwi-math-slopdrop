import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Topology.MetricSpace.Bounded

/-! Any nontrivial affine cut in the axial plane, including one through
the observing annulus centre, has zero deterministic Lebesgue area.
Thus the actual clipped half-open observation tile has compact null
frontier for every positive mesh spacing, without rotating it. -/
noncomputable section
namespace KiwiLean.R404.GPSDeterministicCell
open Set MeasureTheory Metric
open scoped ENNReal NNReal Topology

def lin (a b : ℝ) (z : ℝ × ℝ) : ℝ := a*z.1+b*z.2

theorem level_null (a b t : ℝ) (nonzero : a ≠ 0 ∨ b ≠ 0) :
    (volume : Measure (ℝ × ℝ)) {z | lin a b z = t} = 0 := by
  let L : Set (ℝ × ℝ) := {z | lin a b z = t}
  have m : MeasurableSet L := (isClosed_eq (by unfold lin; fun_prop) continuous_const).measurableSet
  change ((volume : Measure ℝ).prod volume) L = 0
  rcases nonzero with ha|hb
  · rw [Measure.prod_apply_symm m]
    have fiber (y : ℝ) : (volume : Measure ℝ) ((fun x => (x,y)) ⁻¹' L) = 0 := by
      apply measure_mono_null (t := {(t-b*y)/a}) _ (measure_singleton _)
      intro x hx
      change a*x+b*y=t at hx
      change x=(t-b*y)/a
      apply (eq_div_iff ha).mpr
      linarith only [hx,mul_comm x a]
    simp only [fiber,lintegral_zero]
  · rw [Measure.prod_apply m]
    have fiber (x : ℝ) : (volume : Measure ℝ) (Prod.mk x ⁻¹' L) = 0 := by
      apply measure_mono_null (t := {(t-a*x)/b}) _ (measure_singleton _)
      intro y hy
      change a*x+b*y=t at hy
      change y=(t-a*x)/b
      apply (eq_div_iff hb).mpr
      linarith only [hy,mul_comm y b]
    simp only [fiber,lintegral_zero]

def slab (a b lo hi : ℝ) (upperOpen : Bool) : Set (ℝ×ℝ) :=
  {z | lo ≤ lin a b z ∧ if upperOpen then lin a b z < hi else lin a b z ≤ hi}

theorem slab_null (a b lo hi : ℝ) (up : Bool) (nonzero : a≠0 ∨ b≠0) :
    (volume : Measure (ℝ × ℝ)) (frontier (slab a b lo hi up)) = 0 := by
  have c : Continuous (lin a b) := by unfold lin; fun_prop
  have lower : (volume : Measure (ℝ×ℝ)) (frontier {z | lo ≤ lin a b z})=0 := by
    apply measure_mono_null (t:={z | lin a b z=lo}) _ (level_null a b lo nonzero)
    intro z hz
    exact (frontier_le_subset_eq (continuous_const (y := lo)) c hz).symm
  cases up
  · change (volume : Measure (ℝ×ℝ)) (frontier ({z | lo ≤ lin a b z} ∩ {z | lin a b z ≤ hi}))=0
    exact null_frontier_inter lower (measure_mono_null (frontier_le_subset_eq c continuous_const) (level_null a b hi nonzero))
  · change (volume : Measure (ℝ×ℝ)) (frontier ({z | lo ≤ lin a b z} ∩ {z | lin a b z < hi}))=0
    exact null_frontier_inter lower (measure_mono_null (frontier_lt_subset_eq c continuous_const) (level_null a b hi nonzero))

/-- Axial coordinates of the Euclidean half-open deck tile clipped by
the closed axial observation window. The integer grid addresses may be
represented by real `j,k`; there is no generic-position requirement. -/
def axialFootprint (r h j k : ℝ) : Set (ℝ×ℝ) :=
  ((slab 1 0 (-r) r false ∩ slab 0 1 (-r) r false) ∩
    slab 1 (1/2) (j*(2*h)) ((j+1)*(2*h)) true) ∩
    slab 0 (Real.sqrt 3/2) (k*(2*h)) ((k+1)*(2*h)) true

theorem footprint_null (r h j k : ℝ) :
    (volume : Measure (ℝ×ℝ)) (frontier (axialFootprint r h j k))=0 := by
  have ns : Real.sqrt 3 / 2 ≠ 0 := by positivity
  apply null_frontier_inter
  · apply null_frontier_inter
    · exact null_frontier_inter (slab_null _ _ _ _ _ (Or.inl one_ne_zero))
        (slab_null _ _ _ _ _ (Or.inr one_ne_zero))
    · exact slab_null _ _ _ _ _ (Or.inl one_ne_zero)
  · exact slab_null _ _ _ _ _ (Or.inr ns)

theorem footprint_frontier_compact (r h j k : ℝ) :
    IsCompact (frontier (axialFootprint r h j k)) := by
  have sub : axialFootprint r h j k ⊆ closedBall 0 r := by
    intro z hz
    obtain ⟨⟨⟨l,u⟩,_⟩,_⟩ := hz
    change (-r ≤ 1*z.1+0*z.2 ∧ 1*z.1+0*z.2≤r) at l
    change (-r ≤ 0*z.1+1*z.2 ∧ 0*z.1+1*z.2≤r) at u
    rw [mem_closedBall,dist_zero_right,Prod.norm_def,Real.norm_eq_abs,Real.norm_eq_abs,max_le_iff,abs_le,abs_le]
    simpa only [one_mul,zero_mul,add_zero,zero_add] using And.intro l u
  exact (isCompact_closedBall (0 : ℝ×ℝ) r).of_isClosed_subset isClosed_frontier
    (frontier_subset_closure.trans (closure_minimal sub isClosed_closedBall))

#print axioms level_null
#print axioms footprint_null
#print axioms footprint_frontier_compact
end KiwiLean.R404.GPSDeterministicCell
end
