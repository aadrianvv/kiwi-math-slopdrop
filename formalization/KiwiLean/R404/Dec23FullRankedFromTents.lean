import KiwiLean.R404.Dec23LeadingFromContinuousTents
import KiwiLean.R404.Dec23FullLeadingScope

/-! R404 lead (1) including regularity: the only nearcritical limiting volume measurements are scalar means of ordinary bounded continuous tents; there is no hard selected volume law or derivative convergence premise. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem quantitative_leading_from_continuous_tents
    (upper:∀Λ:ℝ,0≤Λ→UniformLocalUpper Λ 1 1)
    (bands:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryTentMean x h))
    (records:PositiveRecordInputs) (exterior:LeadingExteriorPowers) :
    LeadingRankedConclusion:=by
  obtain ⟨F,Fc,_,paths,comp⟩:=compact_leading_from_tent_means upper bands
  have pos (x):0<F x:=by
    obtain ⟨b,bp,lo⟩:=leadingAtom_floor_of_actual_record_products records x
    have out:=paths x id (fun n=>leadingBias n x) tendsto_id (leadingArgument_of_moving_bias tendsto_id tendsto_const_nhds)
    exact bp.trans_le (le_of_tendsto_of_tendsto tendsto_const_nhds out lo)
  have zeroArg (n:ℕ):leadingArgument n critical=0:=by change ((1/2:ℝ)-1/2)*_=0;rw [sub_self,zero_mul]
  have atZero:=paths 0 id (fun _=>critical) tendsto_id (by simpa only [zeroArg] using (tendsto_const_nhds: Tendsto (fun _:ℕ=>(0:ℝ)) atTop (𝓝 0)))
  have tail:=finiteClusterVolumeTail_tendsto_of_scaled_mass critical (by norm_num:(0:ℝ)<5/91)
     (show Tendsto (fun n:ℕ=>(n:ℝ)^(1+5/91:ℝ)*fullVolumeMass critical n) atTop (𝓝 (F 0)) from
       by simpa only [leadingAtom,id_eq,show (1+5/91:ℝ)=96/91 by norm_num] using atZero)
  refine ⟨F,F 0/(5/91:ℝ),Fc,pos,div_pos (pos 0) (by norm_num),by ring,tail,?_,?_⟩
  · intro I ci ε ep
    filter_upwards [leading_compact_relative Fc pos comp ci ep,eventually_gt_atTop (0:ℕ)] with n near np p hp
    rw [leading_cluster_number_eq np];exact near p hp
  · intro H H0 ε ep
    filter_upwards [leading_weighted_error comp exterior H0 ep,eventually_gt_atTop (0:ℕ)] with n near np p
    rw [leading_cluster_number_eq np];exact near p

theorem full_ranked_from_continuous_tents (upper:∀Λ:ℝ,0≤Λ→UniformLocalUpper Λ 1 1)
    (bounds:∀j:ℕ,∀u:ℝ,0<u→UniformLocalUpper 1 j u)
    (tents:∀x:ℝ,∀h:ℕ,0<h→Nonempty (OrdinaryTentMean x h))
    (records:PositiveRecordInputs)(exterior:LeadingExteriorPowers):FullLeadingRankedConclusion:=
  full_leading_of_two_ray_bounds (quantitative_leading_from_continuous_tents upper tents records exterior) bounds

#print axioms full_ranked_from_continuous_tents
end KiwiLean.R404.Triangular.RecordCross
end
