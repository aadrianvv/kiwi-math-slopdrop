import KiwiLean.R033.ClippedNoiseChain
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal

def clippedChainRead (F:FBM.{0} (1/2)){q b:ℝ}(pos:0<q)(bp:0<b)(n:ℕ)
    (R:PathLaw (windowKernel (cutDyad q b n) b))(v:Fin n→F.Ω)(w:R.Ω)(t:ℝ):ℝ:=
  (∑i:Fin n,(clippedDyadWindow F pos bp i.val).X t (v i))+R.X t w

#print axioms clippedChainRead
end KiwiLean.R033
