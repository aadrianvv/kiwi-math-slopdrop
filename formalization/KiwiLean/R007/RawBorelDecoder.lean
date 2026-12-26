import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Constructions.Polish.StronglyMeasurable
import Mathlib.Probability.IdentDistrib
/-! An observable belonging to the L²-closure of actual measurable position
readouts has a genuine single Borel decoder. Its decoding rule also works
for every translated joint realization, by equality of the *joint* law.
This statement does not assume the observed head process independent. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.Gaussian
open Set ProbabilityTheory MeasureTheory Filter
open scoped ENNReal Topology

theorem raw_borel_decoder {Ω X:Type*} [MeasurableSpace Ω] [MeasurableSpace X] {P:Measure Ω}
    (record:Ω→X) {z:ℕ→Lp ℝ 2 P} {target:Lp ℝ 2 P} (d:ℕ→X→ℝ) (md:∀n,Measurable (d n))
    (seen:∀n, ∀ᵐw ∂P,d n (record w)=z n w) (conv:Tendsto z atTop (𝓝 target)):
    ∃ B:X→ℝ,Measurable B ∧ ∀ᵐ w ∂P,B (record w)=target w := by
  obtain ⟨s,_,hs⟩:=(tendstoInMeasure_of_tendsto_Lp conv).exists_seq_tendsto_ae
  refine ⟨fun x=>limUnder atTop (fun n=>d (s n) x),
    (StronglyMeasurable.limUnder (fun n=>(md (s n)).stronglyMeasurable)).measurable,?_⟩
  filter_upwards [hs,ae_all_iff.mpr seen] with w lim eq
  exact (lim.congr fun n=> (eq (s n)).symm).limUnder_eq

theorem transfer_raw_decoder {Ω Ω' X:Type*} [MeasurableSpace Ω] [MeasurableSpace Ω'] [MeasurableSpace X]
    {P:Measure Ω} {Q:Measure Ω'} {u:Ω→X} {v:Ω'→X} {a:Ω→ℝ} {b:Ω'→ℝ}
    (same:IdentDistrib (fun w=>(u w,a w)) (fun w=>(v w,b w)) P Q)
    {B:X→ℝ} (m:Measurable B) (h:∀ᵐw ∂P,B (u w)=a w) :
    ∀ᵐ w ∂Q,B (v w)=b w :=
  same.ae_snd (p:=fun x=>B x.1=x.2) (measurableSet_eq_fun (m.comp measurable_fst) measurable_snd) h
#print axioms raw_borel_decoder
#print axioms transfer_raw_decoder
end KiwiLean.R007.Gaussian
