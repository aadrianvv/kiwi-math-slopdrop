import KiwiLean.R404.Dec23FisherWindowModel
import KiwiLean.R404.Dec23FourArmFisherBootstrap
import KiwiLean.R404.Dec23SmallFourBudget
/-! The short one-arm and rectangle-power estimates consume the SAME
localized finite Russo budget; no strip RSW is assumed here. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped ENNReal Classical Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

theorem short_joint_of_raw_four {c Λ K:ℝ}(hc:0<c)(lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (envelope:∃M D:ℝ,Pivotal.CriticalEnvelope M D)
    (Λ0:0≤Λ)(K1:1≤K)(input:UniformFourBoxWindow Λ K):
    ∃v δ k U V:ℝ,0<v ∧ 0<δ ∧ 0<k ∧ 0<U ∧ 1≤V ∧ ShortJointBudget Λ v δ k U V:=by
  obtain ⟨M,D,env⟩:=envelope
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have V1:1≤V:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans V1).trans (completeCoeff_ge _ _ _))
  obtain ⟨v,vp,v1,pay⟩:=finite_radius_budget B0 Λ0 (show (0:ℝ)<1 by norm_num) (lt_min zero_lt_one (show 0<c/4 by positivity))
  obtain ⟨d,k,U,d2,kp,Up,arms⟩:=near_box_arms_all_integer_scales hc lim env K1
  have dp:0<d:=by linarith
  let δ:=v/d
  have δp:0<δ:=div_pos vp dp
  refine ⟨v,δ,k,U,V,vp,δp,kp,Up,V1,⟨?_⟩⟩
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  filter_upwards [input,eventually_gt_atTop (0:ℝ),decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
    with R raw Rp tiny p near
  have cost:|(p:ℝ)-(critical:ℝ)| *(B*(v*R)^(3/4:ℝ))≤min 1 (c/4):=by
    calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(v*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos vp Rp).le _))
         _ = Λ*B*v^(3/4:ℝ):=by rw [Real.mul_rpow vp.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
         _ ≤ _ := pay
  have ready:FourReady p (v*R) K M D:=by
    refine ⟨near.trans tiny.le,cost.trans (min_le_left _ _),?_⟩
    intro u hu
    exact (raw u ((closer (q:=u) (p:=p) ⟨hu.1.le,hu.2.le⟩).trans near)).mono
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right v1 Rp.le)
  constructor
  · intro L hL bound
    rw [origin_fullPlaneArm_eq_radius hL]
    apply arms ready (cost.trans (min_le_right _ _)) L hL
    calc _ ≤ d*(δ*R):=mul_le_mul_of_nonneg_left bound dp.le
         _ = v*R:=by unfold δ;field_simp [dp.ne']
  · intro t cl u hu
    apply ready.rectangle env K1 cl
    · simpa only [paramSpan,show (critical:ℝ)=1/2 from rfl,min_comm (t:ℝ),max_comm (t:ℝ)] using hu
    exact (Nat.floor_le (mul_pos vp Rp).le).trans (by linarith only [mul_pos vp Rp])

#print axioms short_joint_of_raw_four
end KiwiLean.R404.Triangular
end
