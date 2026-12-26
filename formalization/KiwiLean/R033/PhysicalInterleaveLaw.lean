import KiwiLean.R033.InterleavedIID
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open MeasureTheory
theorem physical_interleave_law {X V:Type*}[MeasurableSpace X][MeasurableSpace V]
    {n:ℕ}(ν:Measure ℝ)[IsProbabilityMeasure ν](P:Measure X)[IsProbabilityMeasure P]
    (Q:Measure V)(g:V→X×X)(h:X→Fin n→ℝ)
    (raw:MeasurePreserving h P (Measure.pi (fun _:Fin n=>ν)))
    (copies:MeasurePreserving g Q (P.prod P)):
    MeasurePreserving (fun z=>interleavePair n (h (g z).1,h (g z).2)) Q (Measure.pi (fun _:Fin (n*2)=>ν)):=by
  let μ:=Measure.pi fun _:Fin n=>ν
  have two:MeasurePreserving (Prod.map h h) (P.prod P) (μ.prod μ):=raw.prod raw
  exact (interleave_iid_law n ν).comp (two.comp copies)
#print axioms physical_interleave_law
end KiwiLean.R033
