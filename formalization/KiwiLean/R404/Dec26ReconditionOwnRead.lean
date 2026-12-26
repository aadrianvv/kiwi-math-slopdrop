import KiwiLean.R404.Dec26JointWhiteSimulator
import KiwiLean.R404.Dec26TwoConditionalDenominators
/-! Change a condition and the score together on the same critical field.
A positive prior for a single program is insufficient here: the
numerator and denominator use the SAME approximating sample/decoder.
The estimate pays a single mismatch, not separate errors for the two
conditional masses. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set MeasureTheory Filter
open scoped Classical Topology
noncomputable section

def decodedEvent {Ω I:Type*}(v:Ω→I→Prop)(f:Ω→(I→Prop)→Prop):Set Ω:={ω|f ω (v ω)}

theorem decoded_condition_change {Ω I:Type*}[MeasurableSpace Ω](μ:Measure Ω)[IsFiniteMeasure μ]
    (v w:Ω→I→Prop)(cond score:Ω→(I→Prop)→Prop){e:ℝ}
    (mismatch:μ.real {ω|∃i,¬(v ω i↔w ω i)}≤e)
    (vp:0<μ.real (decodedEvent v cond))(wp:0<μ.real (decodedEvent w cond))
    (ms:MeasurableSet (decodedEvent v score))(mt:MeasurableSet (decodedEvent w score)):
    |μ.real (decodedEvent v cond∩decodedEvent v score)/μ.real (decodedEvent v cond)-
      μ.real (decodedEvent w cond∩decodedEvent w score)/μ.real (decodedEvent w cond)|
      ≤e/max (μ.real (decodedEvent v cond)) (μ.real (decodedEvent w cond)):=by
  have cmp:=KiwiLean.R404.ConditionalPair.changing_condition_replacement μ (E:={ω|∃i,¬(v ω i↔w ω i)})
      vp wp ms mt (fun ω good=>by
        have eq:v ω=w ω:=funext (fun i=>propext (not_not.mp (fun h=>good ⟨i,h⟩)))
        change (cond ω (v ω)↔cond ω (w ω)) ∧ (cond ω (v ω)→(score ω (v ω)↔score ω (w ω)))
        simp only [eq,iff_self,implies_true, and_self])
  exact cmp.trans (div_le_div_of_nonneg_right mismatch (vp.trans_le (le_max_left ..)).le)

theorem WhitePanelSimulator.recondition_own_field {I:Type}{μ:Measure Config}[IsFiniteMeasure μ]
    {F:I→ℕ→Set Config}{e:ℝ}(S:WhitePanelSimulator μ F e):
    ∀ᶠ n:ℕ in atTop,let v:=fun ω i=>ω∈F i (S.k*n)
                     let w:=fun ω i=>S.accept i (fun j=>ω∈(S.pattern j).event n)
                     ∀cond score:Config→(I→Prop)→Prop,
                      0<μ.real (decodedEvent v cond)→0<μ.real (decodedEvent w cond)→
                      MeasurableSet (decodedEvent v score)→MeasurableSet (decodedEvent w score)→
                      |μ.real (decodedEvent v cond∩decodedEvent v score)/μ.real (decodedEvent v cond)-
                        μ.real (decodedEvent w cond∩decodedEvent w score)/μ.real (decodedEvent w cond)|≤
                        e/max (μ.real (decodedEvent v cond)) (μ.real (decodedEvent w cond)):=by
  filter_upwards [S.mismatch] with n small
  exact fun cond score=>decoded_condition_change μ _ _ cond score small

#print axioms decoded_condition_change
#print axioms WhitePanelSimulator.recondition_own_field
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams

