import KiwiLean.R404.Dec26JointWhiteSimulator
import KiwiLean.R404.Dec25CorridorConditionalError
/-! One simulator uniformly controls all externally chosen same-field
conditioning events of a given minimum mass, even if they depend on
the tests, their colours, the moving marks and the mesh. The error
budget is spent once, before choosing a sign pattern or a condition. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set RimRead MeasureTheory Filter GPSPlane.Cutoff.Moment.Corridor
open scoped Classical Topology
noncomputable section

def WhitePanelSimulator.decoded {I:Type}{μ:Measure Config}{F:I→ℕ→Set Config}{ε:ℝ}
    (S:WhitePanelSimulator μ F ε)(i:I)(n:ℕ)(ω:Config):Prop:=
 S.accept i (fun j=>ω∈(S.pattern j).event n)

theorem WhitePanelSimulator.under_any_condition {I:Type}{μ:Measure Config}[IsFiniteMeasure μ]
    {F:I→ℕ→Set Config}{ε c:ℝ}(S:WhitePanelSimulator μ F (ε*c))(ep:0≤ε)(cp:0<c):
    ∀ᶠ n:ℕ in atTop,∀A:Set Config,c≤μ.real A→∀test:Config→(I→Prop)→Prop,
      |μ.real (A∩{ω|test ω (fun i=>ω∈F i (S.k*n))})/μ.real A-
       μ.real (A∩{ω|test ω (fun i=>S.decoded i n ω)})/μ.real A|≤ε:=by
  filter_upwards [S.mismatch] with n ok
  intro A floor test
  let B:={ω:Config|∃i,¬(ω∈F i (S.k*n)↔S.decoded i n ω)}
  have positive:=cp.trans_le floor
  apply (conditional_replacement μ (B:=B) positive ?_).trans
  · apply (div_le_iff₀ positive).mpr
    exact ok.trans (mul_le_mul_of_nonneg_left floor ep)
  intro ω _ away
  have eq:(fun i=>ω∈F i (S.k*n))=(fun i=>S.decoded i n ω):=by
    funext i
    apply propext
    by_contra no
    exact away ⟨i,no⟩
  exact iff_of_eq (congrArg (test ω) eq)

#print axioms WhitePanelSimulator.under_any_condition
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
