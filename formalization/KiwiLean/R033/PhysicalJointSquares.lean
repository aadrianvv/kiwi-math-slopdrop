import KiwiLean.R033.TrueDensityWitness
import KiwiLean.R033.JointSquareEstimate
/-! The selected original coefficients may now be tested jointly by an arbitrary Borel set. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
theorem physical_joint_squares (F:FBM.{0} (1/2)):
    ∃C:ℝ,0<C ∧ ∀{Y:Type}[MeasurableSpace Y]{a b:ℝ}(ap:0<a)(bp:0<b),2*a≤b→
      ∀(n:ℕ)(R:PathLaw (windowKernel (cutDyad a b n) b))(d:Fin n→Prop)[DecidablePred d]
      (S:Set ℝ),S.Nonempty→(∀x∈S,a≤exp x ∧ exp x≤b)→
      ∀(k h:ℝ→ℝ),Continuous k→Continuous h→(∀x∈S,0≤k x)→(∀x∈S,0≤h x)→
      ∀(ν:{i//¬d i}→Measure Y)[∀i,IsProbabilityMeasure (ν i)](u:{i//¬d i}→Y→F.Ω×F.Ω),
      (∀i,MeasurePreserving (u i) (ν i) (F.μ.prod F.μ))→
      ∀E:Set ({i//¬d i}→Y),MeasurableSet E→
      let V:=Measure.pi ν
      let L:=(Measure.pi (fun _:Subtype d=>F.μ)).prod R.μ
      let A:=doubleSection (pairedReads u)
        (selectedKacWindow F ap bp n R d S k) (selectedKacWindow F ap bp n R d S h)
      ((V.prod (L.prod L)).real (A∩Prod.fst ⁻¹' E)/(V.prod (L.prod L)).real A)^2≤
         V.real E*C^(Fintype.card {i//¬d i}):=by
  obtain ⟨W,mw,hm,dom⟩:=true_density_witness F
  exact joint_square_estimate F window_chain_ready W mw hm dom
#print axioms physical_joint_squares
end KiwiLean.R033
