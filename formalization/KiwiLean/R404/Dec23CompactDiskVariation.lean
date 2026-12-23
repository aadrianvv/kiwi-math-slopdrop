import KiwiLean.R404.Dec23PeriodicOrdinaryArmPrices
/-! Genuine physical first-order critical calibration throughout a bounded
nonzero tilt. No quantitative error for the critical disk theorem is
needed: spatial aperture is fixed before the mesh is removed. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory Pivotal KiwiLean.R398.Arm
open scoped ENNReal NNReal Topology

theorem concrete_disk_transport {M D K:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K):
    ∃B e:ℝ,0≤B ∧ 0<e ∧ ∀ᶠ r:ℝ in atTop,∀p:Icc (0:ℝ) 1, |(p:ℝ)-(critical:ℝ)| * r^(3/4:ℝ)≤e →
    |r^armExponent*euclideanArmProb p r-r^armExponent*diskProb r|≤B*(|(p:ℝ)-(critical:ℝ)| * r^(3/4:ℝ)):=by
  let V:=tripleCoeff M D K
  let B:=pivotalSumConstant (completeCoeff M D V)
  have Vk:1≤V:=K1.trans (tripleCoeff_ge K1 M D)
  have B0:0≤B:=pivotalSumConstant_nonneg ((zero_le_one.trans Vk).trans (completeCoeff_ge _ _ _))
  let e:=min (1/4:ℝ) (1/(B+1))
  have ep:0<e:=lt_min (by norm_num) (one_div_pos.mpr (by linarith only [B0]))
  refine ⟨B,e,B0,ep,?_⟩
  filter_upwards [uniform,eventually_ge_atTop (65536:ℝ)] with r raw big p dose
  have r1:1≤r:=by linarith only [big]
  have rp:0<r:=zero_lt_one.trans_le r1
  let d:=|(p:ℝ)-(critical:ℝ)| * r^(3/4:ℝ)
  have d0:0≤d:=mul_nonneg (abs_nonneg _) (Real.rpow_nonneg rp.le _)
  have lo:d≤1/4:=dose.trans (min_le_left _ _)
  have hi:d*(B+1)≤1:=(le_div_iff₀ (by linarith only [B0]:0<B+1)).mp (dose.trans (min_le_right _ _))
  have four (u:Icc (0:ℝ) 1)(near:|(u:ℝ)-(critical:ℝ)|≤|(p:ℝ)-(critical:ℝ)|):FourPower u r K:=by
    apply raw
    rw [one_mul,Real.rpow_neg rp.le,←one_div,le_div_iff₀ (Real.rpow_pos_of_pos rp _)]
    exact (mul_le_mul_of_nonneg_right near (Real.rpow_nonneg rp.le _)).trans (lo.trans (by norm_num))
  have ready:FourReady p r K M D:=by
    refine ⟨(le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow r1 (by norm_num:0≤(3/4:ℝ)))).trans lo,?_,fun u hu=>four u (closer ⟨hu.1.le,hu.2.le⟩)⟩
    change |(p:ℝ)-(critical:ℝ)| * (B*r^(3/4:ℝ))≤1
    calc _=d*B:=by dsimp only [d];ring
         _≤1:=by nlinarith only [hi,d0]
  have H:=ready.scaled_disk_error env K1 (q:=p) le_rfl big le_rfl
  exact H.trans_eq (by ring)

theorem compact_centered_calibration {M D K c J:ℝ}(env:CriticalEnvelope M D)(K1:1≤K)(uniform:UniformFourBoxWindow 1 K)
    (disk:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))(J0:0≤J):
    ∃d A:ℝ,0<d ∧ 0<A ∧ ∀{ι:Type*}{l:Filter ι}{R:ι→ℝ},Tendsto R l atTop→
       ∀p:ι→Icc (0:ℝ) 1,(∀ᶠ n in l,|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ)≤J)→
       ∀b:ℝ,0<b→b≤d→∀ᶠ n in l, |(b*R n)^armExponent*euclideanArmProb (p n) (b*R n)-c|≤A*b^(3/4:ℝ):=by
  obtain ⟨B,e,B0,ep,move⟩:=concrete_disk_transport env K1 uniform
  obtain ⟨d,dp,_,cap⟩:=finite_radius_budget (by norm_num:0≤(1:ℝ)) J0 zero_lt_one ep
  have Apos:0<B*J+1:=by nlinarith only [mul_nonneg B0 J0]
  refine ⟨d,B*J+1,dp,Apos,?_⟩
  intro ι l R inf p pcap b bp bsmall
  have infb:Tendsto (fun n=>b*R n) l atTop:=inf.const_mul_atTop bp
  have cost:J*b^(3/4:ℝ)≤e:=(mul_le_mul_of_nonneg_left (Real.rpow_le_rpow bp.le bsmall (by norm_num)) J0).trans (by simpa only [mul_one] using cap)
  have tol:=Real.rpow_pos_of_pos bp (3/4:ℝ)
  filter_upwards [inf.eventually (eventually_gt_atTop (0:ℝ)),infb.eventually move,pcap,Metric.tendsto_nhds.mp (disk.comp infb) _ tol] with n rp moving bounded near
  have re:|(p n:ℝ)-(critical:ℝ)| * (b*R n)^(3/4:ℝ)≤J*b^(3/4:ℝ):=by
    rw [Real.mul_rpow bp.le rp.le]
    calc _=(|(p n:ℝ)-(critical:ℝ)| * (R n)^(3/4:ℝ))*b^(3/4:ℝ):=by ring
         _≤_:=mul_le_mul_of_nonneg_right bounded tol.le
  have delta:=moving (p n) (re.trans cost)
  rw [Real.dist_eq] at near
  calc _≤|(b*R n)^armExponent*euclideanArmProb (p n) (b*R n)-(b*R n)^armExponent*diskProb (b*R n)|+
       |(b*R n)^armExponent*diskProb (b*R n)-c|:=abs_sub_le _ _ _
       _≤B*(J*b^(3/4:ℝ))+b^(3/4:ℝ):=add_le_add (delta.trans (mul_le_mul_of_nonneg_left re B0)) near.le
       _=_:=by ring

#print axioms concrete_disk_transport
#print axioms compact_centered_calibration
end KiwiLean.R404.Triangular.RecordCross