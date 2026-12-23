import KiwiLean.R404.Dec23TentCardinalTable
import KiwiLean.R404.Dec23PhysicalTentPacket
import Mathlib.MeasureTheory.Integral.Bochner.Set
/-! The continuous area readout is integrated against actual unconditioned
triangular percolation; the finite-cluster packet is not an assumed
intensity, and the atom at infinity contributes exactly zero. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Finset Real MeasureTheory
open scoped ENNReal Topology BigOperators Classical

def clusterTent (n w:ℕ)(ω:Config):ℝ:=volumeTent ((((clusterVolume ω).toNat:ℝ)-(n:ℝ))/(w:ℝ))

theorem integral_clusterTent (p:Icc (0:ℝ) 1)(n:ℕ){w:ℕ}(wp:0<w):
    (∫ω,clusterTent n w ω ∂siteLaw p)=tentPacket n w p:=by
  let A:=fun k:ℕ=>{ω:Config|clusterVolume ω=(k:ℕ∞)}
  let I:=fun k:ℕ=>(A k).indicator (fun _=>(1:ℝ))
  have meas (k:ℕ):MeasurableSet (A k):=measurable_clusterVolume (measurableSet_singleton _)
  have read (k:ℕ):Integrable (I k) (siteLaw p):=(integrable_const 1).indicator (meas k)
  have prob (k:ℕ):(∫ω,I k ω ∂siteLaw p)=fullVolumeMass p k:=integral_indicator_one (meas k)
  have single (ω:Config)(k:ℕ)(t:ℝ)(kp:0<k):
      (if (clusterVolume ω).toNat=k then t else 0)=t*I k ω:=by
    by_cases h:ω∈A k
    · have eq:=(finite_value_read kp).2 h
      rw [ite_eq_left eq,show I k ω=1 from Set.indicator_of_mem h _,mul_one]
    · have ne:¬(clusterVolume ω).toNat=k:=fun yes=>h ((finite_value_read kp).1 yes)
      rw [ite_eq_right ne,show I k ω=0 from Set.indicator_of_notMem h _,mul_zero]
  have form:clusterTent n w=fun ω=>∑i∈range w,
      (tentSlope w i*I (n+i+1) ω+(1-tentSlope w i)*I (n+w+i+1) ω):=by
    funext ω
    rw [clusterTent,volumeTent_exact_double_ramp n _ wp]
    apply Finset.sum_congr rfl
    intro i _
    exact congrArg₂ (·+·) (single ω _ _ (by omega)) (single ω _ _ (by omega))
  let f (i:ℕ)(ω:Config):=tentSlope w i*I (n+i+1) ω
  let g (i:ℕ)(ω:Config):=(1-tentSlope w i)*I (n+w+i+1) ω
  have F (i):Integrable (f i) (siteLaw p):=(read (n+i+1)).const_mul (tentSlope w i)
  have G (i):Integrable (g i) (siteLaw p):=(read (n+w+i+1)).const_mul (1-tentSlope w i)
  rw [form]
  change (∫ω,∑i∈range w,(f i+g i) ω ∂siteLaw p)=_
  rw [integral_finsetSum (range w) (fun i _=>(F i).add (G i))]
  unfold tentPacket
  apply Finset.sum_congr rfl
  intro i _
  rw [integral_add' (F i) (G i)]
  change (∫ω,tentSlope w i*I (n+i+1) ω ∂siteLaw p)+(∫ω,(1-tentSlope w i)*I (n+w+i+1) ω ∂siteLaw p)=_
  rw [integral_const_mul,integral_const_mul,prob,prob]

#print axioms integral_clusterTent
end KiwiLean.R404.Triangular.RecordCross
end
