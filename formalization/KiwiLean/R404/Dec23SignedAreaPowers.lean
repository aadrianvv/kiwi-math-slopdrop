import KiwiLean.R404.Dec23MicroscopicAreaPrice
import KiwiLean.R404.Dec23CubicMeshCrowding
/-! Genuine ordinary arm bounds through the chosen fractional window, including the endpoint parameter and both colors. This is obtained from the single physical P4 power bound, not postulated at the critical signs. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal Topology

theorem armPower_at_endpoint_from_four {p:Icc (0:ℝ) 1}{r K M D:ℝ}(env:CriticalEnvelope M D) (K1:1≤K)
    (ready:FourReady p r K M D)(four:FourPower p r K):
    ArmPower p r (completeCoeff M D (tripleCoeff M D K)):=by
  have H (q:Icc (0:ℝ) 1)(close:|(q:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|):halfArm q r M:=
    fun x xp xr=>ready.point env K1 x xp (by linarith only [xr,xp]) q close
  have white:=H p le_rfl
  have black:=H (unitInterval.symm p) (by rw [reflected_radius])
  have rg:=abs_le.mp ready.range
  have hc:(critical:ℝ)=1/2:=rfl
  exact env.armPower (K1.trans (tripleCoeff_ge K1 M D)) (by linarith only [rg.1,hc]) (by linarith only [rg.2,hc])
    (four.toMulti env K1 white black) white

theorem compact_endpoint_arm_power {Λ K M D:ℝ}(Λ0:0≤Λ)(K1:1≤K)(env:CriticalEnvelope M D)(four:UniformFourBoxWindow Λ K):
    ∃v:ℝ,0<v ∧ v≤1 ∧ ∀b:ℝ,0<b→b≤v→∀ᶠ R:ℝ in atTop,∀p:Icc (0:ℝ) 1,
      |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ))→ArmPower p (b*R) (completeCoeff M D (tripleCoeff M D K)):=by
  let B:=pivotalSumConstant (completeCoeff M D (tripleCoeff M D K))
  have V1:1≤tripleCoeff M D K:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans V1).trans (completeCoeff_ge _ _ _))
  obtain ⟨v,vp,v1,pay⟩:=finite_radius_budget B0 Λ0 (show (0:ℝ)<1 by norm_num) zero_lt_one
  refine ⟨v,vp,v1,?_⟩
  intro b bp bv
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num:(0:ℝ)<3/4)).const_mul Λ
  filter_upwards [four,decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num)),eventually_gt_atTop (0:ℝ)] with R raw tiny rp p near
  have shrink:b*R≤R:=by simpa only [one_mul] using mul_le_mul_of_nonneg_right (bv.trans v1) rp.le
  have ready:FourReady p (b*R) K M D:=by
    refine ⟨near.trans tiny.le,?_,?_⟩
    · calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(b*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos bp rp).le _))
           _ = Λ*B*b^(3/4:ℝ):=by rw [Real.mul_rpow bp.le rp.le,Real.rpow_neg rp.le];field_simp [(Real.rpow_pos_of_pos rp (3/4:ℝ)).ne']
           _ ≤ Λ*B*v^(3/4:ℝ):=mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le bv (by norm_num)) (mul_nonneg Λ0 B0)
           _ ≤1:=pay
    · intro q cl
      exact (raw q ((closer (q:=q) (p:=p) ⟨cl.1.le,cl.2.le⟩).trans near)).mono shrink
  exact armPower_at_endpoint_from_four env K1 ready ((raw p near).mono shrink)

/-- The cutoff scales actually used in the signed-fragment test. The outer
annulus radius must be well *below* the diameter threshold bR; the inner
cell must still contain the support of the continuous collar. -/
theorem signed_mesh_scales {b:ℝ} (bp:0<b)(small:b≤1/8):
    ∀ᶠ R:ℝ in atTop,let s:=⌈b^3*R⌉₊+1;let t:=⌊b*R/8⌋₊;
      2≤s ∧ s≤t ∧ 4*(t:ℝ)<b*R ∧ b*R≤16*(t:ℝ) ∧ (s:ℝ)≤2*b^3*R ∧ b^3*R≤((s-1:ℕ):ℝ):=by
  filter_upwards [((tendsto_const_mul_atTop_of_pos (pow_pos bp 3)).mpr tendsto_id).eventually_ge_atTop (2:ℝ),
    ((tendsto_const_mul_atTop_of_pos bp).mpr tendsto_id).eventually_ge_atTop (32:ℝ),eventually_gt_atTop (0:ℝ)] with R H big rp
  dsimp only
  let s:=⌈b^3*R⌉₊+1
  let t:=⌊b*R/8⌋₊
  have cp:0≤b^3*R:=by positivity
  have a:b^3*R≤(⌈b^3*R⌉₊:ℝ):=Nat.le_ceil _
  have u:(⌈b^3*R⌉₊:ℝ)<b^3*R+1:=Nat.ceil_lt_add_one cp
  have d:(t:ℝ)≤b*R/8:=Nat.floor_le (by positivity)
  have w:b*R/8<(t:ℝ)+1:=Nat.lt_floor_add_one _
  have sz:(s:ℝ)=(⌈b^3*R⌉₊:ℝ)+1:=Nat.cast_succ _
  have cut:b^3*R≤b*R/64:=by
    have B:=pow_le_pow_left₀ bp.le small 2
    have h:=mul_le_mul_of_nonneg_right B (mul_pos bp rp).le
    nlinarith only [h]
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · exact_mod_cast (show (2:ℝ)≤(s:ℝ) by linarith only [a,H,sz])
  · exact_mod_cast (show (s:ℝ)≤(t:ℝ) by linarith only [u,cut,big,w,sz])
  · linarith only [d,big]
  · linarith only [w,big]
  · change (s:ℝ)≤_
    linarith only [sz,u,H]
  · simpa only [Nat.add_sub_cancel] using a

#print axioms armPower_at_endpoint_from_four
#print axioms compact_endpoint_arm_power
#print axioms signed_mesh_scales
end KiwiLean.R404.Triangular.RecordCross
end
