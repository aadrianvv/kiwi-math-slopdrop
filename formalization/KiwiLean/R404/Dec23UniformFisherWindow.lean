import KiwiLean.R404.Dec23PhysicalFourBoxBudget
import KiwiLean.R404.Dec23MacroscopicArmWindow

/-! Simultaneous all-centre one-arm bounds and both strip laws on any
fixed multiple of R, under one raw four-box upper bound. The constants
are chosen *before* all the Bernoulli parameters, not path by path. -/
noncomputable section
open Set Filter MeasureTheory Real
open scoped Classical ENNReal Topology
namespace KiwiLean.R404.Triangular
open KiwiLean.R398.Arm Pivotal RectPivotal

/-- The raw input contains no triple arms, conditional probabilities,
positive crossings or Fourier observations. The bound is required up to
2R for each ordinary probability parameter in the indicated window. -/
def UniformFourBoxWindow (Λ K : ℝ) : Prop :=
  ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) → FourPower p R K

/-- Output with only genuinely local probabilities, on the full macroscopic
scale. The strip mesh aR may be tiny, but is uniform in p. -/
structure JointFisherGeometry (Λ b a q k U : ℝ) : Prop where
  mesh : 0<a
  strip_pos : 0<q
  strip_le_one : q≤1
  lower_pos : 0<k
  upper_pos : 0<U
  laws : ∀ᶠ R:ℝ in atTop, ∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)|≤Λ*R^(-(3/4:ℝ)) →
    StripWindow p q ⌊a*R⌋₊ ∧ StripWindow (unitInterval.symm p) q ⌊a*R⌋₊ ∧
    ∀z:Site,∀L:ℕ,0<L→(L:ℝ)≤b*R→k*(L:ℝ)^(-armExponent)≤(siteLaw p).real (fullPlaneArm z L) ∧
      (siteLaw p).real (fullPlaneArm z L)≤U*(L:ℝ)^(-armExponent)

/-- Only one prefactor (native R398), plus a single genuine sharp
near-critical four-arm estimate. No endpoint or triple bound is assumed. -/
theorem joint_geometry_from_disk_limit_and_four {c Λ K b:ℝ} (hc:0<c) (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (envelope:∃M D:ℝ,Pivotal.CriticalEnvelope M D)
    (Λ0:0≤Λ) (K1:1≤K) (bp:0<b) (input:UniformFourBoxWindow Λ K):
    ∃a q k U:ℝ,JointFisherGeometry Λ b a q k U := by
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
  obtain ⟨a,q,ap,qp,_,strip⟩:=record_stripWindow_scale Λ0 V1 vp
  let q':=min q 1
  have qp':0<q':=lt_min qp zero_lt_one
  have q1':q'≤1:=min_le_right _ _
  obtain ⟨k',U',kp',Up',wide⟩:=two_sided_arms_widen ap δp bp qp' q1' kp Up
  refine ⟨a,q',k',U',ap,qp',q1',kp',Up',?_⟩
  have decay:Tendsto (fun R:ℝ=>Λ*R^(-(3/4:ℝ))) atTop (𝓝 0):=by
    simpa only [mul_zero] using (tendsto_rpow_neg_atTop (by norm_num : (0:ℝ)<3/4)).const_mul Λ
  have posScale:∀ᶠ R:ℝ in atTop, 2≤a*R:=
    ((tendsto_const_mul_atTop_of_pos ap).mpr tendsto_id).eventually (eventually_ge_atTop _)
  filter_upwards [input,wide,posScale,eventually_gt_atTop (0:ℝ),decay.eventually (eventually_lt_nhds (show (0:ℝ)<1/4 by norm_num))]
    with R raw extend height Rp tiny p near
  have cost:|(p:ℝ)-(critical:ℝ)|*(B*(v*R)^(3/4:ℝ))≤min 1 (c/4):=by
    calc _ ≤ (Λ*R^(-(3/4:ℝ)))*(B*(v*R)^(3/4:ℝ)):=mul_le_mul_of_nonneg_right near (mul_nonneg B0 (Real.rpow_nonneg (mul_pos vp Rp).le _))
         _ = Λ*B*v^(3/4:ℝ):=by rw [Real.mul_rpow vp.le Rp.le,Real.rpow_neg Rp.le]; field_simp [(Real.rpow_pos_of_pos Rp (3/4:ℝ)).ne']
         _ ≤ _ := pay
  have ready:FourReady p (v*R) K M D:=by
    refine ⟨near.trans tiny.le,cost.trans (min_le_left _ _),?_⟩
    intro u hu
    exact (raw u ((closer (q:=u) (p:=p) ⟨hu.1.le,hu.2.le⟩).trans near)).mono
      (by simpa only [one_mul] using mul_le_mul_of_nonneg_right v1 Rp.le)
  have both (t:Icc (0:ℝ) 1) (cl:|(t:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|) : StripWindow t q' ⌊a*R⌋₊ := by
    apply strip_clip
    apply strip (by linarith only [height]) (cl.trans near)
    intro u hu
    apply ready.rectangle env K1 cl
    · simpa only [paramSpan,show (critical:ℝ)=1/2 from rfl,min_comm (t:ℝ),max_comm (t:ℝ)] using hu
    exact (Nat.floor_le (mul_pos vp Rp).le).trans (by linarith only [mul_pos vp Rp])
  have red:=both p le_rfl
  have cmp:=arms ready (cost.trans (min_le_right _ _))
  have full:=extend p red (by
    intro L hL s
    rw [origin_fullPlaneArm_eq_radius hL]
    apply cmp L hL
    calc _ ≤ d*(δ*R):=mul_le_mul_of_nonneg_left s dp.le
         _ = v*R:=by unfold δ; field_simp [dp.ne'])
  refine ⟨red,both _ (reflected_radius p).le,?_⟩
  intro z L hL h
  rw [fullPlaneArm_measureReal_eq_origin]
  exact full L hL h

theorem joint_geometry_from_uniform_four_boxes {c η Λ K b:ℝ} (hc:0<c) (hη:0<η) (disk:DiskPrefactor c η)
    (Λ0:0≤Λ) (K1:1≤K) (bp:0<b) (input:UniformFourBoxWindow Λ K):
    ∃a q k U:ℝ,JointFisherGeometry Λ b a q k U:=
  joint_geometry_from_disk_limit_and_four hc (disk.limit hη) (criticalEnvelope_of_disk hc hη disk) Λ0 K1 bp input

#print axioms joint_geometry_from_uniform_four_boxes
end KiwiLean.R404.Triangular
