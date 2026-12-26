import KiwiLean.R404.Dec26MixedChartRecovery
import KiwiLean.R404.Dec25CorridorLocalGate
/-! Genuine arm charge for a regular signed-atlas gate. The event is
on the ORIGINAL site field, not conditioned on the contour or on any
adversarial painting. A bound for the old ordinary critical four-arm
event therefore applies without independence. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles
open Set RimRead LatticeWalkGraph MeasureTheory ArmMenger GPSPlane.Cutoff.Moment.Seam
open scoped Classical BigOperators
noncomputable section

theorem regular_obstruction_four (ω:Config)(c:Site)(r h:ℕ)(sc:r+2≤h):
    regularObstruction ω c r h →shellArms 2 ω c (r+2) h:=by
  rintro ⟨a,ma,b,mb,⟨u,uf,first⟩,⟨v,vf,last⟩,no⟩
  exact failed_gate_shell sc ma mb uf vf first last no

theorem regular_gate_price {ι:Type*}[Fintype ι](c:ι→Site)(r h:ℕ)(sc:r+2≤h)
    (p:Icc (0:ℝ) 1)(a:ℝ)
    (pay:∀i,(siteLaw p).real {ω|shellArms 2 ω (c i) (r+2) h}≤a):
    (siteLaw p).real {ω|∃i,regularObstruction ω (c i) r h}≤(Fintype.card ι:ℝ)*a:=by
  have sub:{ω|∃i,regularObstruction ω (c i) r h}⊆⋃i:ι,{ω|shellArms 2 ω (c i) (r+2) h}:=by
    rintro ω ⟨i,e⟩;exact mem_iUnion.mpr ⟨i,regular_obstruction_four ω _ _ _ sc e⟩
  apply (measureReal_mono (μ:=siteLaw p) sub).trans
  apply (measureReal_iUnion_fintype_le ..).trans
  calc _≤∑_i:ι,a:=Finset.sum_le_sum (fun i _=>pay i)
       _= _:=by simp

#print axioms regular_gate_price
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles

