import KiwiLean.R404.Dec23SignedCommonMoments
import KiwiLean.R404.Dec23SignedWeightedMeasures
/-! Genuine weak limit of the size-biased real volume measure at fixed
macroscopic crop, for all paths to the same positive OR negative physical
tilt, from common ordinary connection probabilities. The measured
infinite cluster is not deleted from the cropped measure. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory Function KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem signed_common_clipped_weak {ι σ:Type*}[Nonempty σ]{l:Filter ι}[l.IsCountablyGenerated][l.NeBot]
    {R:ι→ℝ}(inf:Tendsto R l atTop)(p:σ→ι→Icc (0:ℝ) 1)(K:ℝ){A:ℝ}(A0:0≤A)
    (arms:∀j,∀ᶠ n in l,radiusPrice (p j n) (R n) K A)
    (tags:∀{m:ℕ},0<m→∀y:Fin m→ℝ×ℝ,Injective (Fin.cons (0:ℝ×ℝ) y)→∃v:ℝ,∀j,
      Tendsto (fun n=>sampledTagMass (p j n) (R n) y) l (𝓝 v)):
    ∃v:FiniteMeasure ℝ,∀j,Tendsto (fun n=>signedWeightedLaw (p j n) (R n) K) l (𝓝 v):=by
  let μ:=fun j n=>signedWeightedLaw (p j n) (R n) K
  let B:=latticeVolumeMomentConstant A*(euclideanCutoffBoxScale K)^volumeExponent
  have Bp:0<B:=mul_pos (latticeVolumeMomentConstant_pos A) (Real.rpow_pos_of_pos (zero_lt_one.trans_le (le_max_left _ _)) _)
  have facts (j:σ):∀ᶠ n in l,FactorialMomentBudget (μ j n:Measure ℝ) B:=by
    filter_upwards [inf.eventually (eventually_ge_atTop (1:ℝ)),arms j] with n big arm
    exact signed_factorial_range (p j n) big A0 arm
  have vals (k:ℕ):∃v:ℝ,∀j,Tendsto (fun n=>∫x,x^k ∂(μ j n:Measure ℝ)) l (𝓝 v):=by
    have mp:0<k+1:=Nat.succ_pos _
    obtain ⟨v,V⟩:=common_signed_clipped_moment inf p K mp A0 arms (tags mp)
    refine ⟨v,fun j=>(V j).congr' ?_⟩
    filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ))] with n rp
    exact (signedWeighted_pow (p j n) rp K k).symm
  obtain ⟨v,_,H⟩:=weak_tendsto_of_common_factorial_moments l μ Bp facts vals
  exact ⟨v,H⟩

#print axioms signed_common_clipped_weak
end KiwiLean.R404.Triangular.RecordCross
