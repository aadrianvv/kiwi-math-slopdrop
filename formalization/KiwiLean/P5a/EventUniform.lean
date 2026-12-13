import KiwiLean.P5a.EventCost
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

/-! A jointly measurable sampler for the actual common event. One
fresh uniform input suffices. The two unrealized completion variables
are not read. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory
noncomputable section

def unitLaw : Measure ℝ := volume.restrict (Set.Ioc 0 1)

instance : IsProbabilityMeasure unitLaw where
  measure_univ := by rw [unitLaw,Measure.restrict_apply_univ,Real.volume_Ioc,sub_zero,
    ENNReal.ofReal_one]

def flipAt (l u t : ℝ) : Bool := if t ≤ u/(l+u) then false else true
def jump (l u t : ℝ) : ℝ := if t ≤ u/(l+u) then -l else u

theorem jump_measurable {Ω : Type*} [MeasurableSpace Ω] {l u t : Ω → ℝ}
    (hl : Measurable l) (hu : Measurable u) (ht : Measurable t) :
    Measurable (fun ω ↦ jump (l ω) (u ω) (t ω)) :=
  Measurable.ite (measurableSet_le ht (hu.div (hl.add hu))) hl.neg hu

namespace Gap
variable (A B : Gap)

theorem coin_from_uniform :
    unitLaw.map (flipAt A.l A.u) = (coin A.left A.right).toMeasure := by
  let p := A.u/(A.l+A.u)
  have hl := A.left
  have hu := A.right
  have hp : 0 ≤ p := by unfold p; positivity
  have hp' : p ≤ 1 := (div_le_one (add_pos hl hu)).mpr (le_add_of_nonneg_left hl.le)
  have hf : Measurable (flipAt A.l A.u) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  apply Measure.ext_of_singleton
  intro b
  rw [unitLaw,Measure.map_apply hf (measurableSet_singleton b),
    Measure.restrict_apply (hf (measurableSet_singleton b)),
    PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton b)]
  cases b
  · have he : flipAt A.l A.u ⁻¹' {false} = Set.Iic p := by
      ext t
      simp [flipAt,p]
    rw [he,Set.inter_comm,Set.Ioc_inter_Iic,inf_eq_right.mpr hp',Real.volume_Ioc,sub_zero]
    rfl
  · have he : flipAt A.l A.u ⁻¹' {true} = Set.Ioi p := by
      ext t
      simp [flipAt,p]
    have hq : 1-p = A.l/(A.l+A.u) := by
      unfold p
      field_simp
      ring
    rw [he,Set.inter_comm,Set.Ioc_inter_Ioi,sup_eq_right.mpr hp,Real.volume_Ioc,hq]
    rfl

theorem jump_from_uniform :
    unitLaw.map (jump A.l A.u) = A.exit.toMeasure := by
  have hf : Measurable (flipAt A.l A.u) :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  have he : jump A.l A.u = A.endpoint ∘ flipAt A.l A.u := by
    funext t
    by_cases hw : t ≤ A.u/(A.l+A.u) <;> simp [jump,endpoint,flipAt,hw]
  have hm : Measurable A.endpoint := measurable_of_countable _
  rw [he,← Measure.map_map hm hf,A.coin_from_uniform,
    PMF.toMeasure_map _ _ hm,A.exit_eq_map]

def step (t : ℝ) := jump (min A.l B.l) (min A.u B.u) t

theorem step_law :
    unitLaw.map (A.step B) = (A.coupled B).toMeasure.map Prod.fst := by
  rw [PMF.toMeasure_map _ _ measurable_fst,(A.marginals B).1]
  exact (A.meet B).jump_from_uniform

theorem step_average {f : ℝ → ℝ} (hf : Measurable f) :
    (∫ t, f (A.step B t) ∂unitLaw) = (A.meet B).average f := by
  have hm : Measurable (A.step B) := jump_measurable measurable_const measurable_const
    measurable_id
  rw [← integral_map hm.aemeasurable hf.aestronglyMeasurable,A.step_law,
    integral_map measurable_fst.aemeasurable hf.aestronglyMeasurable]
  exact A.coupled_integral B hf

end Gap
#print axioms Gap.step_law
#print axioms Gap.step_average
end
end KiwiLean.P5a.Crossing
