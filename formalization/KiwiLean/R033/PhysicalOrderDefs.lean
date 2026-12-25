import KiwiLean.R033.PhysicalMarkDefs
import KiwiLean.R033.SignedBlockTransform
import KiwiLean.R033.BrownianHeight
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal
def pairHeight (F:FBM (1/2)) (q:ℝ) {n:ℕ}(z:SignBlock F n):ℝ:=
  blockHeight F q z.1.1 + blockHeight F q z.1.2

def physicalErrorMark (F:FBM (1/2)) (n:ℕ)(R:ℝ)(z:SignBlock F n):ℝ:=
  physicalMark F n z + sqrt ((2*(n:ℝ))/R)*pairHeight F (2*(n:ℝ)) z

def physicalAtomRead (F:FBM (1/2)) (n:ℕ)(z:SignBlock F n)(b opposite:Bool)(q r J t:ℝ):ℝ:=
  ∑j:Fin n⊕Fin n, if signPosition n q j<r then
    pulse t (if opposite then J-signPosition n q j else signPosition n q j)*
      signLetter n (zeroExtend z.2.1.1) (zeroExtend z.2.2.1) (if b then -1 else 1) j else 0

theorem physicalMark_times_root (F:FBM (1/2)) {n:ℕ}(hn:0<n)(z:SignBlock F n):
    sqrt (2*(n:ℝ))*physicalMark F n z=sqrt (signBlockPrice F n z):=by
  have hp:0<2*(n:ℝ):=by positivity
  change sqrt (2*(n:ℝ))*sqrt _=_
  rw [←Real.sqrt_mul hp.le]
  congr 1
  field_simp


#print axioms physicalMark_times_root
end KiwiLean.R033
