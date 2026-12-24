import KiwiLean.R404.Dec23BoardHellinger
import KiwiLean.R404.Dec23CriticalMaxArm
import KiwiLean.R404.TriangularClippedMoments
import KiwiLean.R404.TriangularMicroscopicArm

/-! No near-critical input, four-arm estimate, Russo pivotal bound, or
scaling process appears. For every fair Euclidean one-arm amplitude, the
true moving Bernoulli laws have the same amplitude throughout the wider
small-tilt regime |2p-1| R^(91/96) → 0. -/
noncomputable section
namespace KiwiLean.R404.Triangular.BoardExposure
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R398.Arm
open scoped ENNReal Classical Topology BigOperators

def diskBoard (R:ℝ):Finset Site:=(finite_euclideanDisk (R+1)).toFinset

theorem diskBoard_eq (R:ℝ):(diskBoard R:Set Site)={x|euclideanRadius x<R+1}:=(finite_euclideanDisk _).coe_toFinset

def hits (R:ℝ):Finset (Leaf (diskBoard R) {0}):=Finset.univ.filter (fun a=>∃x∈a.val,R≤euclideanRadius x)

theorem disk_arm_reading {R:ℝ}(rp:0<R):
    (reading (diskBoard R) {0}) ⁻¹' (hits R:Set (Leaf (diskBoard R) {0}))={ω|EuclideanArm R ω}:=by
  ext ω
  change reading (diskBoard R) {0} ω ∈ hits R ↔ EuclideanArm R ω
  rw [euclideanArm_iff_bounded_first_exit rp]
  simp only [hits,Finset.mem_filter,Finset.mem_univ,true_and]
  constructor
  · rintro ⟨x,hx,far⟩
    obtain ⟨r,rr,v⟩:=mem_reached.mp hx
    have rr0:r=0:=Finset.mem_singleton.mp rr
    subst r
    rw [diskBoard_eq] at v
    exact ⟨x,far,v.target_mem.2,v⟩
  · rintro ⟨x,far,_,v⟩
    refine ⟨x,mem_reached.mpr ⟨0,Finset.mem_singleton_self _,?_⟩,far⟩
    rwa [diskBoard_eq]

theorem reached_card_le_clipped {B:Finset Site}{R:ℝ}(sub:(B:Set Site)⊆latticeBox R)(ω:Config):
    ((reached B {0} ω).card:ℝ)≤truncatedVolume R ω:=by
  have inside:(reached B {0} ω:Set Site)⊆originCluster ω∩latticeBox R:=by
    intro x hx
    obtain ⟨r,rr,w⟩:=mem_reached.mp hx
    have eq:r=0:=Finset.mem_singleton.mp rr
    subst r
    exact ⟨mem_originCluster_iff_walk.mpr (w.mono inter_subset_left),sub w.target_mem.2⟩
  change ((reached B {0} ω).card:ℝ)≤((originCluster ω∩latticeBox R).ncard:ℝ)
  exact_mod_cast ((Set.ncard_coe_finset _).symm.le.trans (Set.ncard_le_ncard inside ((finite_latticeBox R).subset inter_subset_right)))

theorem disk_exposure_bound {R:ℝ}(leR:1≤R)(p:Icc (0:ℝ) 1)(small:|2*(p:ℝ)-1|≤1/2):
    (sqrt (euclideanArmProb p R)-sqrt (diskProb R))^2≤
      2*(2*(p:ℝ)-1)^2*(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical):=by
  have rp:0<R:=zero_lt_one.trans_le leR
  have stopped:=hellinger (hits R) p small
  dsimp only at stopped
  rw [disk_arm_reading rp,expected_explored] at stopped
  apply stopped.trans
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  have sub:(diskBoard R:Set Site)⊆latticeBox (4*R):=by
    rw [diskBoard_eq];intro x hx
    change (siteRadius x:ℝ)≤4*R
    linarith only [latticeRadius_le_twice_euclidean x,(show euclideanRadius x<R+1 from hx),leR]
  exact integral_mono_of_nonneg (ae_of_all _ (fun ω=>Nat.cast_nonneg _))
    (by simpa only [pow_one] using integrable_truncatedVolume_pow (4*R) 1 (siteLaw critical))
    (ae_of_all _ (reached_card_le_clipped sub))

theorem moving_arm_hellinger_from_disk {c:ℝ}(cp:0<c)
    (lim:Tendsto (fun R:ℝ=>R^armExponent*diskProb R) atTop (𝓝 c)):
    ∃C:ℝ,0<C ∧ ∀(R:ℝ),1≤R→∀p:Icc (0:ℝ) 1, |2*(p:ℝ)-1|≤1/2 →
      |sqrt (R^armExponent*euclideanArmProb p R)-sqrt (R^armExponent*diskProb R)| ≤
        C*(|2*(p:ℝ)-1| *R^(91/96:ℝ)):=by
  obtain ⟨K,k,Kp,_kp,arms⟩:=critical_box_arms_from_disk_limit cp lim
  let M:ℝ:=(volumeArmConstant K*(2:ℝ)^armExponent)^2*72*16
  have Mp:0<M:=by
    have A:0<volumeArmConstant K:=zero_lt_one.trans_le (volumeArmConstant_ge_one K)
    dsimp only [M];positivity
  refine ⟨sqrt (2*M),Real.sqrt_pos.mpr (by positivity),?_⟩
  intro R r1 p small
  have rp:0<R:=zero_lt_one.trans_le r1
  let u:=2*(p:ℝ)-1
  have m:=integral_truncatedVolume_pow_le_clipped_scale r1 (by norm_num:(1:ℝ)≤4) (by decide:0<1) critical Kp.le
    (fun L h _=>(arms L h).2)
  have moment:(∫ω,truncatedVolume (4*R) ω ∂siteLaw critical) ≤ M*R^(volumeExponent-armExponent):=by
    simpa [M, show (4:ℝ)^2=16 by norm_num] using m
  have diff: (sqrt (euclideanArmProb p R)-sqrt (diskProb R))^2 ≤ 2*u^2*(M*R^(volumeExponent-armExponent)) :=
    (disk_exposure_bound r1 p small).trans (mul_le_mul_of_nonneg_left moment (by positivity))
  have a0:0≤R^armExponent:=Real.rpow_nonneg rp.le _
  have f0:0≤R^(91/96:ℝ):=Real.rpow_nonneg rp.le _
  rw [Real.sqrt_mul a0,Real.sqrt_mul a0,←mul_sub,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply (sq_le_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)) (mul_nonneg (Real.sqrt_nonneg _) (mul_nonneg (abs_nonneg _) f0))).mp
  rw [mul_pow,mul_pow,Real.sq_sqrt a0,Real.sq_sqrt (mul_pos (by norm_num) Mp).le,mul_pow,sq_abs,sq_abs]
  have eq:(R^(91/96:ℝ))^2=R^volumeExponent:=by
    rw [←Real.rpow_mul_natCast rp.le];norm_num [volumeExponent]
  have ex:R^armExponent*R^(volumeExponent-armExponent)=R^volumeExponent:=by
    rw [←Real.rpow_add rp];congr 1;ring
  calc R^armExponent*(sqrt (euclideanArmProb p R)-sqrt (diskProb R))^2 ≤ R^armExponent*(2*u^2*(M*R^(volumeExponent-armExponent))):=
        mul_le_mul_of_nonneg_left diff a0
       _ = (2*M)*(u^2*(R^(91/96:ℝ))^2):=by rw [eq,←ex];ring


theorem moving_arm_same_amplitude {ι:Type*}{L:Filter ι}{c:ℝ}(cp:0<c)
    (lim:Tendsto (fun r:ℝ=>r^armExponent*diskProb r) atTop (𝓝 c))
    (R:ι→ℝ)(grow:Tendsto R L atTop)(p:ι→Icc (0:ℝ) 1)
    (tilt:Tendsto (fun i=>|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ)) L (𝓝 0)):
    Tendsto (fun i=>(R i)^armExponent*euclideanArmProb (p i) (R i)) L (𝓝 c):=by
  obtain ⟨C,_Cp,H⟩:=moving_arm_hellinger_from_disk cp lim
  let A:=fun i=>(R i)^armExponent*euclideanArmProb (p i) (R i)
  let D:=fun i=>(R i)^armExponent*diskProb (R i)
  have fairLim:Tendsto D L (𝓝 c):=lim.comp grow
  have bound:Tendsto (fun i=>C*(|2*(p i:ℝ)-1| *(R i)^(91/96:ℝ))) L (𝓝 0):=by
    simpa only [mul_zero] using tilt.const_mul C
  have close:Tendsto (fun i=>sqrt (A i)-sqrt (D i)) L (𝓝 0):=by
    apply (tendsto_zero_iff_abs_tendsto_zero _).mpr
    apply squeeze_zero' (Eventually.of_forall (fun _=>abs_nonneg _)) _ bound
    filter_upwards [grow.eventually_ge_atTop (1:ℝ),tilt.eventually (eventually_lt_nhds (show (0:ℝ)<1/2 by norm_num))] with i large small
    apply H _ large
    exact (le_mul_of_one_le_right (abs_nonneg _) (Real.one_le_rpow large (by norm_num))).trans small.le
  have sum:Tendsto (fun i=>sqrt (A i)) L (𝓝 (sqrt c)):=by
    simpa only [zero_add,sub_add_cancel] using close.add fairLim.sqrt
  have sq:=sum.pow 2
  rw [Real.sq_sqrt cp.le] at sq
  apply sq.congr'
  filter_upwards [grow.eventually_ge_atTop (0:ℝ)] with i hi
  exact Real.sq_sqrt (mul_nonneg (Real.rpow_nonneg hi _) (show 0≤euclideanArmProb (p i) (R i) from measureReal_nonneg))

#print axioms moving_arm_same_amplitude

#print axioms disk_arm_reading
#print axioms disk_exposure_bound
#print axioms moving_arm_hellinger_from_disk
end KiwiLean.R404.Triangular.BoardExposure