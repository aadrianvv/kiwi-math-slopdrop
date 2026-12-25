import KiwiLean.R404.RingRoughSignalDraw

/-! Exact transport from Lebesgue measure on the unit interval to the
entire countable joint law. A single uniform variable works even if
the finite-dimensional laws have zero atoms or vary with the mesh. -/
noncomputable section
namespace KiwiLean.R404.GPSRoom.Signals
open Set MeasureTheory Filter
open scoped Classical Topology

def uniform : Measure ℝ := volume.restrict (Ico 0 1)

instance : IsProbabilityMeasure uniform := by
  constructor
  simp [uniform,Real.volume_Ico]

variable (ν : Measure Tape) [IsProbabilityMeasure ν]

def sample (x : ℝ) : Tape := if x ∈ Ico (0:ℝ) 1 then draw ν x else fun _ => false

theorem sample_word (n : ℕ) (u : Tape) :
    sample ν ⁻¹' word n u ∩ Ico 0 1 = bucket ν n u := by
  ext x
  rw [← draw_word,mem_inter_iff,mem_preimage,and_comm]
  exact and_congr_right fun h => by rw [sample,ite_eq_left h]

theorem sample_measurable : Measurable (sample ν) := by
  apply measurable_of_words
  intro n u
  have eq : sample ν ⁻¹' word n u = bucket ν n u ∪
      ((Ico (0:ℝ) 1)ᶜ ∩ (fun _ : ℝ => fun _ : ℕ => false) ⁻¹' word n u) := by
    rw [← sample_word]
    ext x
    by_cases h : x ∈ Ico (0:ℝ) 1 <;> simp [h,sample]
  rw [eq]
  exact measurableSet_Ico.union (measurableSet_Ico.compl.inter
    ((word_measurable ..).preimage measurable_const))

theorem sample_law : MeasurePreserving (sample ν) uniform ν := by
  have ms := sample_measurable ν
  refine ⟨ms,?_⟩
  let : IsProbabilityMeasure (uniform.map (sample ν)) := by
    constructor; rw [Measure.map_apply ms MeasurableSet.univ,preimage_univ,measure_univ]
  apply prefix_ext
  intro n u
  rw [Measure.map_apply ms (word_measurable ..),uniform,Measure.restrict_apply
    ((word_measurable ..).preimage ms),sample_word,bucket,Real.volume_Ico,add_sub_cancel_left,
    Measure.real,ENNReal.ofReal_toReal (measure_ne_top _ _)]

#print axioms sample_law
end KiwiLean.R404.GPSRoom.Signals
