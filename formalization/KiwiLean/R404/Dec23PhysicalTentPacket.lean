import KiwiLean.R404.Dec23ContinuousTentAverage
import KiwiLean.R404.TriangularDyadicDecomposition
/-! Literal finite-cluster packet reading for any Bernoulli parameter. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open scoped ENNReal Topology BigOperators Classical

def tentPacket (n w:ℕ)(p:Icc (0:ℝ) 1):ℝ:=
  ∑i∈range w,(tentSlope w i*fullVolumeMass p (n+i+1)+(1-tentSlope w i)*fullVolumeMass p (n+w+i+1))

theorem tentAverage_eq_packet (n w:ℕ)(p:Icc (0:ℝ) 1):
    tentAverage (fun k=>(n:ℝ)^(96/91:ℝ)*fullVolumeMass p k) n w=(n:ℝ)^(96/91:ℝ)*tentPacket n w p/(w:ℝ):=by
  unfold tentAverage tentPacket
  rw [Finset.mul_sum]
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  ring

#print axioms tentAverage_eq_packet
end KiwiLean.R404.Triangular.RecordCross
end
