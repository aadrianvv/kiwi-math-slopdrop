import KiwiLean.R404.Dec23LeadingWeighted
import KiwiLean.R404.Dec23LeadingPositivity
import KiwiLean.R404.Dec23FinitePhysicalTail

/-! The exact *leading* R404 assertion from physical compact first
differences, real unconditioned mesoscopic band laws, actual positive
reservoir products and real exterior decay. No differentiability or limit
theorem for a companion derivative, no separate critical tail amplitude
and no profile/point-mass limit are postulated. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory
open KiwiLean.R398.Arm
open scoped ENNReal Topology

theorem leading_cluster_number_eq {n:ℕ} (np:0<n) (p:Icc (0:ℝ) 1):
    (n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))=leadingAtom n p:=by
  have nr:0<(n:ℝ):=by exact_mod_cast np
  have ex:(n:ℝ)^(96/91:ℝ)*(n:ℝ)=(n:ℝ)^(187/91:ℝ):=by rw [←Real.rpow_add_one nr.ne'];norm_num
  rw [←ex,leadingAtom];field_simp [nr.ne']

def LeadingRankedConclusion:Prop:=
    ∃F:ℝ→ℝ,∃cV:ℝ, Continuous F ∧ (∀x,0<F x) ∧ 0<cV ∧ F 0=(5/91:ℝ)*cV ∧
    Tendsto (fun n:ℕ=>(n:ℝ)^(5/91:ℝ)*finiteClusterVolumeTail critical n) atTop (𝓝 cV) ∧
    (∀I:Set ℝ,IsCompact I→∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1,leadingArgument n p∈I→
      |(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))/F (leadingArgument n p)-1|≤ε) ∧
    (∀H:ℝ,0≤H→∀ε:ℝ,0<ε→∀ᶠ n:ℕ in atTop,∀p:Icc (0:ℝ) 1,
      (1+|leadingArgument n p|)^H*|(n:ℝ)^(187/91:ℝ)*(fullVolumeMass p n/(n:ℝ))-F (leadingArgument n p)|≤ε)

theorem leading_ranked_of_physical_bands
    (upper:∀Λ:ℝ,0≤Λ→UniformLocalUpper Λ 1 1)
    (bands:∀x:ℝ,∀h:ℕ,0<h→Nonempty (MesoscopicMassLaw x h))
    (records:PositiveRecordInputs) (exterior:LeadingExteriorPowers) :
    LeadingRankedConclusion:=by
  obtain ⟨F,Fc,_,paths,comp⟩:=compact_leading_of_ordinary_band_laws upper bands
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

#print axioms leading_cluster_number_eq
#print axioms leading_ranked_of_physical_bands
end KiwiLean.R404.Triangular.RecordCross
end
