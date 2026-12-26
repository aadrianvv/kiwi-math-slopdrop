import KiwiLean.R033.FourPhysicalPolynomial
import KiwiLean.R033.NegativeFourReads
import KiwiLean.R033.GlobalBarrierScalar
import KiwiLean.R033.MiddleReflection
/-! Genuine finite-polynomial sign survival implies four Gaussian constraints
with the computed physical walls; the shared middle is charged only once.
All hypotheses on the coupled raw vector here are samplewise primitive
identities; no implication about Gaussian/reference survival is postulated. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

theorem true_polynomial_gaussian_barrier (F:FBM (1/2)){n:ℕ}(hn:Even n)
    (z:Fin 3→DyadicWorld F)(good:∀u:Fin 3,∀i,fullPrimitiveMatch F (2^i) (z u i))
    (global:∀x:ℝ,(kac (n+1) (degreeAssembly F n z)).eval x≤0)
    (rev sg:Bool)(t:ℝ):
    let H:=2*(n/4)
    let R:ℝ:=(H:ℝ)+2
    let N:=prefixCover H
    (∑i∈range N,refPiece F (refOrdering F z rev) i R sg t) ≤
      (∑i∈range N,ownCharge F (refOrdering F z rev) i R t)+
      sqrt 2*middleMark n R (ordinaryPhysicalStream F (z 2))*blockProfile (log R) t+
      (∑i∈range N,oppositeCharge F (refOrdering F z (!rev)) i R t):=by
  dsimp only
  let R:ℝ:=((2*(n/4):ℕ):ℝ)+2
  have C:middleMark n R (centerOrdering F n z rev)=middleMark n R (ordinaryPhysicalStream F (z 2)):=by
    cases rev with
    | false=>rfl
    | true=>exact middleMark_reflection n R (ordinaryPhysicalStream F (z 2))
  have P:=degreeAssembly_four_envelopes F hn z good rev sg t
  dsimp only at P
  rw [C] at P
  have B:=all_negative_shifted_Kac hn (degreeAssembly F n z) global rev sg t
  exact lower_reference_by_error P B
#print axioms true_polynomial_gaussian_barrier
end KiwiLean.R033
