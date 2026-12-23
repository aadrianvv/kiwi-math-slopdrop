import KiwiLean.R404.Dec23AllIntermediateCrops
import KiwiLean.R404.Dec23FullPlaneSpatialClusters
import KiwiLean.R404.Dec23SpatialTestCount
/-! An actual averaging kernel for moving roots in one common sampling window.
The root window need not be a union of boxes, and a bias-dependent infinite
component is never manufactured into a finite low-mass observation. -/
noncomputable section
namespace KiwiLean.R404.Triangular.HeavyRim
open Set MeasureTheory Pivotal RecordCross KiwiLean.R398.Arm
open scoped ENNReal Classical BigOperators

theorem measurable_fullStatistic (f:ℕ→ℝ):Measurable (fullStatistic f):=by
  let g:ℕ∞→ℝ:=fun x=>if x≠⊤ then f x.toNat else 0
  change Measurable (fun w:Config=>if (originCluster w).Finite then f (originCluster w).encard.toNat else 0)
  simpa only [Function.comp_def,g,clusterVolume,Set.encard_ne_top_iff]
    using (measurable_of_countable g).comp measurable_clusterVolume

theorem measurable_visible_statistic (W:Set Site)(f:ℕ→ℝ):
    Measurable (fun w:Config=>f (originCluster w∩W).ncard):=by
  apply (measurable_of_countable (fun x:ℕ∞=>f x.toNat)).comp
  apply measurable_encard_family
  intro x
  by_cases hx:x∈W
  · simpa only [Set.mem_inter_iff,hx,and_true] using measurableSet_mem_originCluster x
  · simp [hx]

theorem measurable_crop_mismatch (m N:ℕ):
    MeasurableSet {w|fullStatistic (cropCode m) w≠boxStatistic (cropCode m) N w}:=
  (measurableSet_eq_fun (measurable_fullStatistic _) (measurable_visible_statistic (boxAround 0 N) _)).compl

theorem translated_crop_code {m N:ℕ} (w:Config)(z:Site)
    (good:fullStatistic (cropCode m) (shiftConfig z w)=boxStatistic (cropCode m) N (shiftConfig z w))
    (W:Set Site)(fin:W.Finite)(large:boxAround z N⊆W)
    (f:ℕ→ℝ)(cut:∀n,m≤n→f n=0):
    fullStatistic f (shiftConfig z w)=f (spatialCluster w z∩W).ncard:=by
  let τ:Site→Site:=fun x=>z+x
  have inj:Function.Injective τ:=fun _ _ h=>add_left_cancel h
  have tfin:(τ ⁻¹' W).Finite:=fin.preimage inj.injOn
  have contains:boxAround 0 N⊆τ ⁻¹' W:=by
    intro x h
    apply large
    change latticeDist z (z+x)≤N
    simpa only [latticeDist_add_left,add_zero] using
      (show latticeDist (z+0) (z+x)≤N from (latticeDist_add_left z 0 x).symm ▸ h)
  have im:τ '' (originCluster (shiftConfig z w) ∩ τ ⁻¹' W)=spatialCluster w z ∩ W:=by
    rw [Set.image_inter_preimage,spatialCluster_eq_shift]
  rw [←im,Set.ncard_image_of_injective _ inj]
  exact crop_code_controls_every_window m N _ good _ tfin contains f cut

theorem per_root_crop_loss (w:Config)(I:Finset Site)(W:Set Site)(fin:W.Finite)(m N:ℕ)
    (large:∀z∈I,boxAround z N⊆W)(f:ℕ→ℝ)(unit:∀a,0≤f a ∧ f a≤1)(cut:∀a,m≤a→f a=0):
    |(∑z∈I,fullStatistic f (shiftConfig z w))-(∑z∈I,f (spatialCluster w z∩W).ncard)|≤
      spatialBandCount I {v|fullStatistic (cropCode m) v≠boxStatistic (cropCode m) N v} w:=by
  rw [←Finset.sum_sub_distrib]
  calc _≤∑z∈I,|fullStatistic f (shiftConfig z w)-f (spatialCluster w z∩W).ncard|:=Finset.abs_sum_le_sum_abs _ _
       _≤_:=by
          apply Finset.sum_le_sum
          intro z zi
          by_cases h:fullStatistic (cropCode m) (shiftConfig z w)=boxStatistic (cropCode m) N (shiftConfig z w)
          · rw [translated_crop_code w z h W fin (large z zi) f cut,sub_self,abs_zero]
            exact Set.indicator_nonneg (fun _ _=>zero_le_one) _
          · have mem:w∈shiftConfig z ⁻¹' {v|fullStatistic (cropCode m) v≠boxStatistic (cropCode m) N v}:=h
            rw [Set.indicator_of_mem mem,abs_le]
            have H:0≤fullStatistic f (shiftConfig z w) ∧ fullStatistic f (shiftConfig z w)≤1:=by
              unfold fullStatistic
              split
              · exact unit _
              · exact ⟨le_rfl,zero_le_one⟩
            have V:=unit (spatialCluster w z ∩ W).ncard
            constructor <;> linarith only [V.1,V.2,H.1,H.2]

theorem spatial_crop_majorant {K k:ℝ}(K0:0≤K)(kp:0<k)
    (arms:∀x:Site,∀r:ℕ,0<r→ k*(r:ℝ)^(-armExponent)≤(siteLaw critical).real (fullPlaneArm x r) ∧
       (siteLaw critical).real (fullPlaneArm x r)≤K*(r:ℝ)^(-armExponent)):
    ∃q:ℝ,0<q ∧ q≤1 ∧ ∀p:Set.Icc (0:ℝ) 1,∀ t n N s:ℕ,20≤t→s≤32*t→640*stride t n≤N→∀I:Finset Site,
      ∃E:Config→ℝ,Measurable E ∧
       (∫w,E w ∂siteLaw p)≤(I.card:ℝ)*((siteLaw p).real (fullPlaneArm 0 s)*(1-q)^n) ∧
       ∀w:Config,∀W:Set Site,W.Finite→(∀z∈I,boxAround z N⊆W)→∀f:ℕ→ℝ,(∀a,0≤f a ∧ f a≤1)→
       (∀a,reservoirCoreThreshold k (8*t)≤a→f a=0)→
       |(∑z∈I,fullStatistic f (shiftConfig z w))-(∑z∈I,f (spatialCluster w z∩W).ncard)|≤E w:=by
  obtain ⟨q,qp,q1,safe⟩:=finite_crop_probability K0 kp arms
  refine ⟨q,qp,q1,?_⟩
  intro p t n N s ht hs fits I
  let m:=reservoirCoreThreshold k (8*t)
  let A:= {w|fullStatistic (cropCode m) w≠boxStatistic (cropCode m) N w}
  have me:MeasurableSet A:=measurable_crop_mismatch m N
  refine ⟨spatialBandCount I A,measurable_spatialBandCount I me,?_,?_⟩
  · rw [spatialBandCount_mean p I me]
    exact mul_le_mul_of_nonneg_left (safe p t n N s ht hs fits (cropCode m) (fun _ h=>ite_eq_right (not_lt.mpr h))) (Nat.cast_nonneg _)
  · intro w W fin large f unit cut
    exact per_root_crop_loss w I W fin m N large f unit cut

#print axioms translated_crop_code
#print axioms spatial_crop_majorant
end KiwiLean.R404.Triangular.HeavyRim
end
