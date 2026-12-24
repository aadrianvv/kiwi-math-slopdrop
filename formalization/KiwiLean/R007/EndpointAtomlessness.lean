import KiwiLean.R007.EndpointSeries
import KiwiLean.R007.EndpointInterval
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
/-! Atomlessness of the infinite reference cut. The entire remainder
is independent of the first paired exponential, uniformly for the
finite sums, and L² convergence transfers the interval bound. -/
set_option autoImplicit false
noncomputable section
namespace KiwiLean.R007.BlockFourier
open MeasureTheory ProbabilityTheory Filter Set Finset
open scoped ENNReal Topology

theorem finite_ref_intervalCap {k n:ℕ} (hk:0<k) :
    intervalCap (refLaw.map (expBasket (capRatio k) (Finset.Ioc 0 (n+1)))) := by
  let s:=Finset.Ioc 0 (n+1)
  have h1:1∈s:=by dsimp [s];simp
  let f(i:ℕ) (z:RefSpace):ℝ:=capRatio k i*lap (z i)
  have M(i:ℕ):Measurable (f i):=by dsimp [f];fun_prop
  have I : IndepFun (∑j∈s.erase 1,f j) (f 1) refLaw :=
    (coord_loss_indep (capRatio k)).indepFun_finsetSum_of_notMem M (notMem_erase 1 s)
  have E:expBasket (capRatio k) s=(fun z=>(∑j∈s.erase 1,f j) z+f 1 z) := by
    funext z;simp only [Finset.sum_apply]
    exact (sum_erase_add _ _ h1).symm
  have W:capRatio k 1=1:=by unfold capRatio;simp [min_eq_left (show (1:ℝ)≤k by exact_mod_cast hk)]
  have F : f 1=lap ∘ Function.eval 1 := by funext z;simp [f,W]
  have C:intervalCap (refLaw.map (f 1)) := by
    rw [F,←Measure.map_map measurable_lap (measurable_pi_apply 1)]
    have P:MeasurePreserving (Function.eval 1) refLaw (unitExp.prod unitExp):=
      measurePreserving_eval_infinitePi _ _
    rw [P.map_eq];exact lap_intervalCap
  rw [E]
  exact add_indep_intervalCap refLaw _ _ (by fun_prop) (M 1) I C

theorem trunc_intervalCap {k:ℕ} (hk:0<k) (n:ℕ):
    intervalCap (refLaw.map (refTrunc k n : RefSpace→ℝ)) := by
  unfold refTrunc
  rw [Measure.map_congr ((expBasketLp _ _).coeFn_toLp)]
  exact finite_ref_intervalCap hk

theorem atom_zero_of_interval_caps {Ω:Type*} [MeasurableSpace Ω] (μ:Measure Ω) [IsProbabilityMeasure μ]
    {X:ℕ→Ω→ℝ} {Y:Ω→ℝ} (C:∀j,intervalCap (μ.map (X j))) (hX:∀j,AEMeasurable (X j) μ)
    (conv:TendstoInMeasure μ X atTop Y) (a:ℝ):
    μ.real {z | Y z=a}=0 := by
  by_contra H
  let c:=μ.real {z | Y z=a}
  have hc:0<c:=lt_of_le_of_ne measureReal_nonneg (Ne.symm H)
  let ε:=c/8
  have he:0<ε:=by dsimp [ε];positivity
  have T:=(tendstoInMeasure_iff_measureReal_dist.mp conv) ε he
  obtain ⟨j,hj⟩:=(T.eventually (gt_mem_nhds (half_pos hc))).exists
  have B : μ.real {z | X j z∈Set.Icc (a-ε) (a+ε)} ≤ 2*ε := by
    have A:=C j (a-ε) (a+ε)
    rw [Measure.map_apply_of_aemeasurable (hX j) measurableSet_Icc] at A
    have N : 0≤ a+ε-(a-ε) := by linarith
    have J:=ENNReal.toReal_mono (by finiteness) A
    rw [ENNReal.toReal_ofReal N] at J
    exact J.trans_eq (by ring)
  have U : {z | Y z=a}⊆ {z | X j z∈Set.Icc (a-ε) (a+ε)}∪{z | ε ≤ dist (X j z) (Y z)} := by
    intro z hz
    change Y z=a at hz
    by_cases D:ε≤dist (X j z) (Y z)
    · exact Or.inr D
    · left;rw [hz,Real.dist_eq] at D
      obtain ⟨h₁,h₂⟩:=abs_lt.mp (lt_of_not_ge D)
      exact ⟨by linarith,by linarith⟩
  have J:=(measureReal_mono (μ:=μ) U).trans (measureReal_union_le _ _)
  change c≤ _ at J
  change μ.real {z | ε ≤ dist (X j z) (Y z)}<c/2 at hj
  dsimp [ε] at B; linarith

theorem left_reference_atomless {k:ℕ} (hk:0<k) {Z:Lp ℝ 2 refLaw}
    (conv:Tendsto (refTrunc k) atTop (𝓝 Z)) (a:ℝ) :
    refLaw.real {z | Z z=a}=0 :=
  atom_zero_of_interval_caps refLaw (trunc_intervalCap hk)
    (fun n=>(Lp.aestronglyMeasurable (refTrunc k n)).aemeasurable)
    (tendstoInMeasure_of_tendsto_Lp conv) a

#print axioms left_reference_atomless
end KiwiLean.R007.BlockFourier
