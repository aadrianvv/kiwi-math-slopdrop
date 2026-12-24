import KiwiLean.R404.Dec24ShapeWeakLawTails
import KiwiLean.R404.Dec24ShapeExactSequence
/-! One tightness function for *every* sequence of moving real meshes
with the same limiting raw bias and positive relative population.
Only the trajectory-dependent entry threshold is allowed to vary. -/
noncomputable section
namespace KiwiLean.R404.Triangular.Shape
open Set Filter MeasureTheory ProbabilityTheory
open scoped ENNReal NNReal Topology
attribute [local instance] shapeWeakMeasurable shapeWeakBorel
theorem uniform_sequence_shape_tightness {lam v:ℝ}(vp:0<v)
    (tail:CompactRadiusTail (|lam|+1) (v/2) (v+1)):
    ∃A:ℝ,0≤A ∧ Tendsto (compactEnvelope A (shapeRate/2)) atTop (𝓝 0) ∧
     ∀s:ShapeExactSequence lam v,∀ᶠ i in atTop,∀ k:ℕ,
       s.law i (shapeCompact (Real.toNNReal (v+1)) k)ᶜ≤compactEnvelope A (shapeRate/2) k:=by
  obtain ⟨A,a,vanish,est⟩:=actual_compact_shape_tail (by linarith:0≤v+1) tail
  refine ⟨A,a,vanish,fun s=>?_⟩
  have bnd:∀ᶠ i:ℕ in atTop, |((s.p i:ℝ)-1/2)*(s.R i)^(3/4:ℝ)| < |lam|+1:=
    s.bias.abs.eventually (gt_mem_nhds (by linarith))
  have low:∀ᶠ i:ℕ in atTop, v/2 < (s.n i:ℝ)/(s.R i)^volumeExponent:=
    s.size.eventually (lt_mem_nhds (by linarith))
  have hi:∀ᶠ i:ℕ in atTop, (s.n i:ℝ)/(s.R i)^volumeExponent < v+1:=
    s.size.eventually (gt_mem_nhds (by linarith))
  filter_upwards [s.large.eventually est,bnd,low,hi] with i T bi li hi' k
  rw [abs_mul,abs_of_nonneg (Real.rpow_nonneg (s.positiveR i).le _)] at bi
  have dpos:=Real.rpow_pos_of_pos (s.positiveR i) volumeExponent
  exact T (s.p i) bi.le (s.n i) ((lt_div_iff₀ dpos).mp li).le ((div_lt_iff₀ dpos).mp hi').le (s.positive i) k
#print axioms uniform_sequence_shape_tightness
end KiwiLean.R404.Triangular.Shape
