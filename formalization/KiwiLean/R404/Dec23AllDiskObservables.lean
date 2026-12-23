import KiwiLean.R404.Dec23AdaptiveMovingArm
/-! The same estimate holds, uniformly, for EVERY observable of the stopped
disk exploration. In particular use size, an arbitrary set of finite cluster
masses, boundary contacts, or any finite summary of the one-root trace. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def eventOf {B A:Finset Site}(S:Finset (Leaf B A)):Set Config:=(reading B A) ⁻¹' (S:Set (Leaf B A))

theorem disk_observable_bound {R:ℝ}(leR:1≤R)(S:Finset (Leaf (diskBoard R) {0}))(p:Icc (0:ℝ) 1)(small:|2*(p:ℝ)-1|≤1/2):
    (sqrt ((siteLaw p).real (eventOf S))-sqrt ((siteLaw critical).real (eventOf S)))^2≤
      2*(2*(p:ℝ)-1)^2*(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical):=by
  have stopped:=hellinger S p small
  dsimp only at stopped
  rw [expected_explored] at stopped
  apply stopped.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub:(diskBoard R:Set Site)⊆latticeBox (4*R):=by
    rw [diskBoard_eq];intro x hx
    change (siteRadius x:ℝ)≤4*R
    linarith only [latticeRadius_le_twice_euclidean x,(show euclideanRadius x<R+1 from hx),leR]
  exact integral_mono_of_nonneg (ae_of_all _ (fun ω=>Nat.cast_nonneg _))
    (by simpa only [pow_one] using integrable_truncatedVolume_pow (4*R) 1 (siteLaw critical))
    (ae_of_all _ (reached_card_le_clipped sub))

theorem all_disk_readouts_from_critical_arm {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)):
    ∃C:ℝ,0<C ∧ ∀(R:ℝ),1≤R→∀(S:Finset (Leaf (diskBoard R) {0}))(p:Icc (0:ℝ) 1), |2*(p:ℝ)-1|≤1/2 →
      |sqrt (R^armExponent*(siteLaw p).real (eventOf S))-sqrt (R^armExponent*(siteLaw critical).real (eventOf S))| ≤
        C*(|2*(p:ℝ)-1| *R^(91/96:ℝ)):=by
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit cp lim
  let M:ℝ:=(volumeArmConstant K*(2:ℝ)^armExponent)^2*72*16
  have Mp:0<M:=by
    have A:0<volumeArmConstant K:=zero_lt_one.trans_le (volumeArmConstant_ge_one K)
    dsimp only [M];positivity
  refine ⟨sqrt (2*M),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro R r1 S p small
  have rp:0<R:=zero_lt_one.trans_le r1
  let u:=2*(p:ℝ)-1
  have m:=integral_truncatedVolume_pow_le_clipped_scale r1 (by norm_num:(1:ℝ)≤4) (by decide:0<1) critical Kp.le
    (fun L h _=>(arms L h).2)
  have moment:(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical) ≤ M*R^(volumeExponent-armExponent):=by
    simpa [M, show (4:ℝ)^2=16 by norm_num] using m
  have diff: (sqrt ((siteLaw p).real (eventOf S))-sqrt ((siteLaw critical).real (eventOf S)))^2 ≤ 2*u^2*(M*R^(volumeExponent-armExponent)) :=
    (disk_observable_bound r1 S p small).trans (mul_le_mul_of_nonneg_left moment (by positivity))
  have a0:0≤R^armExponent:=Real.rpow_nonneg rp.le _
  have f0:0≤R^(91/96:ℝ):=Real.rpow_nonneg rp.le _
  rw [Real.sqrt_mul a0,Real.sqrt_mul a0,←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) f0))).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt a0,Real.sq_sqrt (mul_pos (by norm_num) Mp).le,mul_pow,sq_abs,sq_abs]
  have eq:(R^(91/96:ℝ))^2=R^volumeExponent:=by
    rw [←Real.rpow_mul_natCast rp.le];norm_num [volumeExponent]
  have ex:R^armExponent*R^(volumeExponent-armExponent)=R^volumeExponent:=by
    rw [←Real.rpow_add rp];congr 1;ring
  calc R^armExponent*(sqrt ((siteLaw p).real (eventOf S))-sqrt ((siteLaw critical).real (eventOf S)))^2 ≤ R^armExponent*(2*u^2*(M*R^(volumeExponent-armExponent))):=
        mul_le_mul_of_nonneg_left diff a0
       _ = (2*M)*(u^2*(R^(91/96:ℝ))^2):=by rw [eq,←ex];ring



#print axioms disk_observable_bound
#print axioms all_disk_readouts_from_critical_arm
end KiwiLean.R404.Triangular.BoardExposure