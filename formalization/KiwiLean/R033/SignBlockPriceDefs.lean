import KiwiLean.R033.BrownianCellEnvelope
import KiwiLean.R033.StitchedVector
/-! An actual measurable, unconditional L² discrepancy on the same
two-noise/original-coefficient space. No independence of observations
from their Gaussian reference is assumed. The envelope dominates
every log-time and every two-site prefix of the physical block. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R033
open Set ProbabilityTheory MeasureTheory Filter Real Finset KiwiLean.P4b KiwiLean.P4b.FBM
open scoped ENNReal Topology

abbrev SignBlock (F:FBM (1/2))(n:ℕ):= (F.Ω×F.Ω)×(PairPaths n×PairPaths n)

theorem cellEnvelopeSq_meas (n:ℕ):Measurable (cellEnvelopeSq n):=
  continuous_sqrt.measurable.comp (Finset.measurable_fun_sum _ (fun j _=>(cellArc_meas n j).norm.pow_const 4))

def brownPrice (F:FBM (1/2))(n:ℕ)(w:F.Ω):ℝ:=cellEnvelopeSq n (F.block n w)

def signBlockPrice (F:FBM (1/2))(n:ℕ)(z:SignBlock F n):ℝ:=
  4*(pathLoss z.2.1+pathLoss z.2.2+16*(brownPrice F (2*n) z.1.1+brownPrice F (2*n) z.1.2))

theorem brownPrice_meas (F:FBM (1/2))(n:ℕ):Measurable (brownPrice F n):=
  (cellEnvelopeSq_meas n).comp (F.block_measurable _)

theorem signBlockPrice_meas (F:FBM (1/2))(n:ℕ):Measurable (signBlockPrice F n):=
  measurable_const.mul ((((pathLoss_meas n).comp (measurable_fst.comp measurable_snd)).add
    ((pathLoss_meas n).comp (measurable_snd.comp measurable_snd))).add (measurable_const.mul
    (((brownPrice_meas F (2*n)).comp (measurable_fst.comp measurable_fst)).add
       ((brownPrice_meas F (2*n)).comp (measurable_snd.comp measurable_fst)))))

#print axioms signBlockPrice_meas
end KiwiLean.R033
