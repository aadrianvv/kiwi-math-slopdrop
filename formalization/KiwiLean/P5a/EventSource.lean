import KiwiLean.P5a.EventSampler
import KiwiLean.P5a.Restart
import Mathlib.Probability.Independence.InfinitePi

/-! A countable stream of independent proposal pairs and independent
uniforms. Any measurable state read from the strict prefix is fresh
against the next pair, and both are fresh against the next uniform. -/
namespace KiwiLean.P5a.Crossing
open MeasureTheory ProbabilityTheory Filter Renewal
noncomputable section

abbrev Proposal := ℝ × ℝ
abbrev Tape := ℕ → Proposal × ℝ

variable (π : Measure Proposal) [IsProbabilityMeasure π]

def source : Measure Tape := Measure.infinitePi (fun _ : ℕ ↦ π.prod unitLaw)

instance : IsProbabilityMeasure (source π) := by unfold source; infer_instance

def proposal (n : ℕ) (ω : Tape) := (ω n).1
def toss (n : ℕ) (ω : Tape) := (ω n).2

theorem proposal_meas (n : ℕ) : Measurable (proposal n) :=
  measurable_fst.comp (measurable_pi_apply n)

theorem toss_meas (n : ℕ) : Measurable (toss n) :=
  measurable_snd.comp (measurable_pi_apply n)

theorem slot_law (n : ℕ) : (source π).map (fun ω ↦ ω n) = π.prod unitLaw :=
  Measure.infinitePi_map_eval (fun _ : ℕ ↦ π.prod unitLaw) n

theorem proposal_law (n : ℕ) : (source π).map (proposal n) = π := by
  change (source π).map (Prod.fst ∘ (fun ω : Tape ↦ ω n)) = _
  rw [← Measure.map_map measurable_fst (measurable_pi_apply n),slot_law,
    Measure.map_fst_prod,measure_univ,one_smul]

theorem toss_law (n : ℕ) : (source π).map (toss n) = unitLaw := by
  change (source π).map (Prod.snd ∘ (fun ω : Tape ↦ ω n)) = _
  rw [← Measure.map_map measurable_snd (measurable_pi_apply n),slot_law,
    Measure.map_snd_prod,measure_univ,one_smul]

theorem tape_law : PathLaw (source π) := by
  refine ⟨iIndepFun_infinitePi (P := fun _ : ℕ ↦ π.prod unitLaw)
    (X := fun _ ↦ id) (fun _ ↦ measurable_id),?_⟩
  exact fun i j ↦ ⟨(measurable_pi_apply i).aemeasurable,(measurable_pi_apply j).aemeasurable,
    (slot_law π i).trans (slot_law π j).symm⟩

theorem fresh_slot {α : Type*} [MeasurableSpace α] {Y : Tape → α}
    (n : ℕ) (hy : Measurable Y) (hp : ∀ x y, (∀ j < n, x j = y j) → Y x = Y y) :
    IndepFun Y (proposal n) (source π) ∧
    IndepFun (fun ω ↦ (Y ω,proposal n ω)) (toss n) (source π) := by
  have hi : IndepFun Y (fun ω : Tape ↦ ω n) (source π) := by
    refine Forest.indep_of_disjoint (Classical.arbitrary (Proposal × ℝ))
      (tape_law π).indep (fun j ↦ measurable_pi_apply j)
      (Set.Iio_disjoint_Ici (le_refl n)) hy (measurable_pi_apply n) ?_ ?_
    · exact fun x y he ↦ hp x y (fun _ hj ↦ he hj)
    · exact fun _ _ he ↦ he (Set.mem_Ici.mpr le_rfl)
  have hh : IndepFun Y (proposal n) (source π) := hi.comp measurable_id measurable_fst
  refine ⟨hh,?_⟩
  have hz := hy.prodMk (proposal_meas n)
  have ht := toss_meas n
  have he := hi.map_prod_eq_prod_map_map hy.aemeasurable (measurable_pi_apply n).aemeasurable
  rw [slot_law] at he
  rw [indepFun_iff_map_prod_eq_prod_map_map hz.aemeasurable ht.aemeasurable,
    hh.map_prod_eq_prod_map_map hy.aemeasurable (proposal_meas n).aemeasurable,
    proposal_law,toss_law,← MeasurableEquiv.prodAssoc.map_measurableEquiv_injective.eq_iff,
    Measure.prodAssoc_prod,Measure.map_map MeasurableEquiv.prodAssoc.measurable (hz.prodMk ht)]
  exact he

#print axioms fresh_slot
end
end KiwiLean.P5a.Crossing
