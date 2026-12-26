import KiwiLean.R033.ReverseLimitCut
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousMap

/-! The reversed rows are the differences of cumulative low-frequency
paths, all written in one log clock. Every cumulative path is recovered
from the corresponding suffix as soon as the paths tend to zero in
the compact-open topology. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset
open scoped ENNReal NNReal Topology

abbrev ReverseHistory := ℕ → C(ℝ,ℝ)

def reverseRows (z : ReverseHistory) : ReverseHistory := fun j => z j - z (j+1)

def reverseSum (y : ReverseHistory) : C(ℝ,ℝ) :=
  limUnder atTop (fun n => ∑ i ∈ range n, y i)

theorem reverseRows_continuous : Continuous reverseRows :=
  continuous_pi fun i => (continuous_apply i).sub (continuous_apply (i+1))

theorem reverseSum_measurable : Measurable reverseSum := by
  let f := fun (n : ℕ) (y : ReverseHistory) => ∑ i ∈ range n, y i
  have sm (n : ℕ) : StronglyMeasurable (f n) :=
    (continuous_finsetSum _ (fun i _ => continuous_apply i)).stronglyMeasurable
  exact (StronglyMeasurable.limUnder (l := atTop) sm).measurable

theorem reverseSum_suffix_measurable (m : ℕ) : Measurable (reverseSum ∘ suffixAt m) :=
  reverseSum_measurable.comp (Measurable.of_eval (fun j => measurable_pi_apply (m+j)))

theorem reverse_rows_telescope (m n : ℕ) (z : ReverseHistory) :
    (∑ i ∈ range n, suffixAt m (reverseRows z) i) = z m - z (m+n) := by
  simpa only [suffixAt,reverseRows,← Nat.add_assoc,Nat.add_zero] using
    sum_range_sub' (fun i => z (m+i)) n

theorem reverseSum_suffix {z : ReverseHistory} (small : Tendsto z atTop (𝓝 0)) (m : ℕ) :
    reverseSum (suffixAt m (reverseRows z)) = z m := by
  have tl : Tendsto (fun n => z (m+n)) atTop (𝓝 0) :=
    small.comp (tendsto_atTop_mono (fun n => Nat.le_add_left n m) tendsto_id)
  have lim := (tendsto_const_nhds (x := z m)).sub tl
  rw [sub_zero] at lim
  unfold reverseSum
  simp_rw [reverse_rows_telescope]
  exact lim.limUnder_eq

#print axioms reverseSum_measurable
#print axioms reverseSum_suffix
end KiwiLean.R033
