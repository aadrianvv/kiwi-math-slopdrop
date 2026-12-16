import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith

/-! # R191 §2: the part of a convex body visible from its reflection

The volume estimate needs neither an interiority hypothesis nor a null
boundary assertion. In fact it holds for arbitrary containers: cover the
symmetric part by the cap and its reflection, counting any overlap twice.
-/
set_option autoImplicit false

open MeasureTheory Set
open scoped ENNReal

namespace KiwiLean.R191

variable {E : Type*} [NormedAddCommGroup E]

/-- The centrally symmetric part of `K` about `z`, in the original coordinates. -/
def macbeath (K : Set E) (z : E) : Set E := {w | w ∈ K ∧ z + z - w ∈ K}

theorem isClosed_macbeath {K : Set E} (hK : IsClosed K) (z : E) :
    IsClosed (macbeath K z) :=
  hK.inter (hK.preimage (continuous_const.sub continuous_id))

theorem isCompact_macbeath {K : Set E} (hK : IsCompact K) (z : E) :
    IsCompact (macbeath K z) :=
  hK.of_isClosed_subset (isClosed_macbeath hK.isClosed z) (fun _ hw => hw.1)

theorem isClosed_macbeath_graph {K : Set E} (hK : IsClosed K) :
    IsClosed {p : E × E | p.2 ∈ macbeath K p.1} :=
  (hK.preimage continuous_snd).inter
    (hK.preimage ((continuous_fst.add continuous_fst).sub continuous_snd))

variable [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

/-- A cap containing `z` has at least half the volume of `macbeath K z`. -/
theorem measure_macbeath_le {K : Set E} {z : E} (μ : Measure E) [μ.IsAddHaarMeasure]
    (l : E →L[ℝ] ℝ) (a : ℝ) (h : a ≤ l z) :
    μ (macbeath K z) ≤ 2 * μ {w | w ∈ K ∧ a ≤ l w} := by
  let C := {w | w ∈ K ∧ a ≤ l w}
  let R := fun w => z + z - w
  have hR : μ (R ⁻¹' C) = μ C := by
    unfold R
    simp only [sub_eq_add_neg]
    change μ (Neg.neg ⁻¹' ((fun w => z + z + w) ⁻¹' C)) = _
    rw [Measure.measure_preimage_neg, measure_preimage_add]
  have cover : macbeath K z ⊆ C ∪ R ⁻¹' C := by
    intro w hw
    by_cases hw' : a ≤ l w
    · exact Or.inl ⟨hw.1, hw'⟩
    right
    refine ⟨hw.2, ?_⟩
    change a ≤ l (z + z - w)
    rw [map_sub, map_add]
    linarith
  refine (measure_mono cover).trans ((measure_union_le _ _).trans_eq ?_)
  rw [hR, two_mul]

/-- The family of all caps of volume at most `t`. Allowing the zero
functional includes the empty cap and, for large `t`, the full body. -/
def smallCaps (μ : Measure E) (K : Set E) (t : ℝ≥0∞) : Set (Set E) :=
  {C | μ C ≤ t ∧ ∃ (l : E →L[ℝ] ℝ) (a : ℝ), C = {w | w ∈ K ∧ a ≤ l w}}

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem smallCaps_subset {μ : Measure E} {K C : Set E} {t : ℝ≥0∞}
    (hC : C ∈ smallCaps μ K t) : C ⊆ K := by
  obtain ⟨_, l, a, rfl⟩ := hC
  exact fun _ hw => hw.1

omit [FiniteDimensional ℝ E] [BorelSpace E] in
theorem convex_smallCaps {μ : Measure E} {K C : Set E} {t : ℝ≥0∞}
    (hK : Convex ℝ K) (hC : C ∈ smallCaps μ K t) : Convex ℝ C := by
  obtain ⟨_, l, a, rfl⟩ := hC
  exact hK.inter (convex_halfSpace_ge l.toLinearMap.isLinear a)

theorem measure_macbeath_le_of_smallCaps {μ : Measure E} [μ.IsAddHaarMeasure]
    {K C : Set E} {t : ℝ≥0∞} (hC : C ∈ smallCaps μ K t) {z : E} (hz : z ∈ C) :
    μ (macbeath K z) ≤ 2 * t := by
  obtain ⟨ht, l, a, rfl⟩ := hC
  exact (measure_macbeath_le μ l a hz.2).trans (mul_le_mul_right ht 2)

end KiwiLean.R191
