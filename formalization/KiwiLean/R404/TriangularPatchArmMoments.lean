import KiwiLean.R404.TriangularVolumeFactorialMoment

/-! R404 §8, (17): ordinary fourth moments for an unanchored patch
of local arm tests. This uses the actual Bernoulli site law and
the checked lattice nearest-neighbor graph sum. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical Topology BigOperators

namespace KiwiLean.R404

open VolumeGraph in
theorem unanchoredGraph_sum_le {ι β : Type*} [Fintype ι] [Fintype β]
    [DecidableEq ι] [DecidableEq β] {W : β → β → ℝ} {C : ℝ} (h : LocalSummation W C)
    (root : ι) (E : Finset (ι × ι)) (hLoop : Loopless E) (hOut : OutDegreeOne E) :
    (∑ x : ι → β, graphWeight W E x) ≤ C^Fintype.card ι := by
  let e : (Σ b : β, AnchoredAssignment root b) ≃ (ι → β) :=
    Equiv.sigmaFiberEquiv (fun f : ι → β => f root)
  have hc : 0 < Fintype.card ι := Fintype.card_pos_iff.mpr ⟨root⟩
  calc
    _ = ∑ b : β, ∑ x : AnchoredAssignment root b, graphWeight W E x.val := by
      rw [← e.sum_comp (graphWeight W E),Fintype.sum_sigma]
      rfl
    _ ≤ ∑ _b : β, C^(Fintype.card ι-1) := Finset.sum_le_sum
      (fun b _ => anchoredGraph_sum_le h root b E hLoop hOut)
    _ = (Fintype.card β : ℝ)*C^(Fintype.card ι-1) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    _ ≤ C*C^(Fintype.card ι-1) := mul_le_mul_of_nonneg_right h.zero_edges
      (pow_nonneg h.bound_nonneg _)
    _ = _ := by
      rw [mul_comm,← pow_succ]
      congr 1
      omega

namespace Triangular

def patchArmCount (z : Site) (M : ℕ) (ω : Config) : ℝ :=
  ∑ x : boxAround 0 M, (fullPlaneArm (z+x.val) M).indicator (fun _ => (1:ℝ)) ω

theorem patchArmCount_measurable (z : Site) (M : ℕ) : Measurable (patchArmCount z M) :=
  Finset.measurable_sum _ fun x _ => measurable_const.indicator (measurableSet_fullPlaneArm (z+x.val) M)

theorem patchArmCount_nonneg (z : Site) (M : ℕ) (ω : Config) : 0 ≤ patchArmCount z M ω :=
  Finset.sum_nonneg fun _ _ => Set.indicator_nonneg (fun _ _ => zero_le_one) _

theorem fullPlaneArm_eq_preimage_shift_add (z x : Site) (L : ℕ) :
    fullPlaneArm (z+x) L = shiftConfig z ⁻¹' fullPlaneArm x L := by
  rw [fullPlaneArm_eq_preimage_shift (z+x),fullPlaneArm_eq_preimage_shift x,← preimage_comp]
  congr 1
  funext ω y
  exact congrArg ω (add_assoc z x y)

theorem patchArmCount_shift (z : Site) (M : ℕ) (ω : Config) :
    patchArmCount z M ω = patchArmCount 0 M (shiftConfig z ω) := by
  apply Finset.sum_congr rfl
  intro x _
  have E := fullPlaneArm_eq_preimage_shift_add z x.val M
  by_cases h : ω ∈ fullPlaneArm (z+x.val) M
  · have hh : shiftConfig z ω ∈ fullPlaneArm x.val M := by
      change ω ∈ shiftConfig z ⁻¹' fullPlaneArm x.val M
      exact E ▸ h
    simp [h,hh]
  · have hh : shiftConfig z ω ∉ fullPlaneArm x.val M := by
      change ω ∉ shiftConfig z ⁻¹' fullPlaneArm x.val M
      exact E ▸ h
    simp [h,hh]

theorem patchArmCount_fourth_eq_joint_sum (M : ℕ) (p : Set.Icc (0:ℝ) 1) :
    (∫ ω, patchArmCount 0 M ω ^ 4 ∂siteLaw p) =
      ∑ x : Fin 4 → boxAround 0 M, (siteLaw p).real (⋂ i, fullPlaneArm (x i).val M) := by
  have E (ω : Config) : patchArmCount 0 M ω ^ 4 =
      ∑ x : Fin 4 → boxAround 0 M,
        (⋂ i, fullPlaneArm (x i).val M).indicator (fun _ => (1:ℝ)) ω := by
    unfold patchArmCount
    simp only [zero_add]
    rw [show (∑ x : boxAround 0 M, (fullPlaneArm x.val M).indicator (fun _ => (1:ℝ)) ω)^4 =
      ∏ _i : Fin 4, ∑ x : boxAround 0 M, (fullPlaneArm x.val M).indicator (fun _ => (1:ℝ)) ω by simp,
      Fintype.prod_sum]
    apply Finset.sum_congr rfl
    intro x _
    by_cases h : ω ∈ ⋂ i, fullPlaneArm (x i).val M
    · rw [indicator_of_mem h]
      exact Finset.prod_eq_one fun i _ => indicator_of_mem (mem_iInter.mp h i) _
    · rw [indicator_of_notMem h]
      obtain ⟨i,hi⟩ := not_forall.mp (fun hh => h (mem_iInter.mpr hh))
      exact Finset.prod_eq_zero (Finset.mem_univ i) (indicator_of_notMem hi _)
  simp_rw [E]
  rw [integral_finsetSum]
  · exact Finset.sum_congr rfl fun x _ => integral_indicator_one
      (MeasurableSet.iInter fun i => measurableSet_fullPlaneArm (x i).val M)
  · exact fun x _ => (integrable_const 1).indicator
      (MeasurableSet.iInter fun i => measurableSet_fullPlaneArm (x i).val M)

theorem jointPatchArms_le_prod_nearestArm {ι : Type*} [Fintype ι] [Nontrivial ι]
    (p : Set.Icc (0:ℝ) 1) {M : ℕ} (x : ι → boxAround 0 M) :
    (siteLaw p).real (⋂ i, fullPlaneArm (x i).val M) ≤
      ∏ i, nearestArmFactor p (fun j => (x j).val) i := by
  let v (i : ι) := (x i).val
  let J := {i : ι // 0 < nearestArmRadius v i}
  have hD : Pairwise (fun i j : J =>
      Disjoint (boxAround (v i.val) (nearestArmRadius v i.val))
        (boxAround (v j.val) (nearestArmRadius v j.val))) :=
    fun i j h => nearestArmBoxes_disjoint v (fun he => h (Subtype.ext he)) i.property
  have hPro := fullPlaneArms_iInter_eq_prod p (fun i : J => v i.val) (fun i => nearestArmRadius v i.val) hD
  have hSub : (⋂ i, fullPlaneArm (x i).val M) ⊆ ⋂ i : J, fullPlaneArm (v i.val) (nearestArmRadius v i.val) := by
    intro ω h
    apply mem_iInter.mpr
    intro i
    obtain ⟨y,hy,hw⟩ := mem_iInter.mp h i.val
    exact ⟨y,(nearestArmRadius_le_of_box v (fun j => (x j).property) i.val).trans hy,hw⟩
  refine (measureReal_mono hSub).trans_eq (hPro.trans ?_)
  let f (i : ι) := (siteLaw p).real (fullPlaneArm (v i) (nearestArmRadius v i))
  change (∏ i : J, f i.val) = _
  rw [show (Finset.univ : Finset J) = (Finset.univ : Finset ι).subtype (fun i => 0 < nearestArmRadius v i) by
    ext i; simp,Finset.prod_subtype_eq_prod_filter,Finset.prod_filter]
  rfl

open VolumeGraph in
theorem jointPatchArms_le_graph_sum {M : ℕ} (hM : 0 < M) {ι : Type*}
    [Fintype ι] [Nontrivial ι] [DecidableEq ι] (p : Set.Icc (0:ℝ) 1) (x : ι → boxAround 0 M)
    {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)) :
    (siteLaw p).real (⋂ i, fullPlaneArm (x i).val M) ≤
      ((volumeArmConstant K)^Fintype.card ι/((M:ℝ)^armExponent)^Fintype.card ι) *
        ∑ f : NeighborMap ι, graphWeight (volumeKernel M) (neighborEdges f) x := by
  let u := fun i : ι => (x i).val
  let f : NeighborMap ι := fun i =>
    ⟨(exists_nearestLatticeDist u i).choose,(exists_nearestLatticeDist u i).choose_spec.1⟩
  have hf (i : ι) : latticeDist (x i).val (x (f i).val).val = nearestLatticeDist u i :=
    (exists_nearestLatticeDist u i).choose_spec.2
  have hGraph := graphWeight_neighborEdges_eq x f hf
  let C := (volumeArmConstant K)^Fintype.card ι
  let D := ((M:ℝ)^armExponent)^Fintype.card ι
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 ≤ C := pow_nonneg (zero_le_one.trans (volumeArmConstant_ge_one K)) _
  have hFactor (i : ι) : nearestArmFactor p u i ≤
      volumeArmConstant K*(1+(nearestLatticeDist u i:ℝ))^(-armExponent) := by
    refine nearestArmFactor_le_weight p u i hK fun h => ?_
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius h]
    exact hArm _ h (nearestArmRadius_le_half_of_box x i)
  calc
    _ ≤ ∏ i, nearestArmFactor p u i := jointPatchArms_le_prod_nearestArm p x
    _ ≤ ∏ i, volumeArmConstant K*(1+(nearestLatticeDist u i:ℝ))^(-armExponent) :=
      Finset.prod_le_prod₀ (fun i _ => by unfold nearestArmFactor; split_ifs <;> positivity) fun i _ => hFactor i
    _ = C/D * graphWeight (volumeKernel M) (neighborEdges f) x := by
      rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,hGraph]
      change C*(∏ i, (1+(nearestLatticeDist u i:ℝ))^(-armExponent)) = C/D*(D*_)
      rw [← mul_assoc,div_mul_cancel₀ _ hD.ne']
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (f := fun f' => graphWeight (volumeKernel M) (neighborEdges f') x)
        (fun f' _ => graphWeight_nonneg (volumeKernel_localSummation M hM) (neighborEdges f') x)
        (Finset.mem_univ f)) (div_nonneg hC hD.le)

open VolumeGraph in
set_option maxHeartbeats 1200000 in
theorem patchArmCount_fourth_moment (p : Set.Icc (0:ℝ) 1) (z : Site) {M : ℕ} (hM : 0 < M)
    {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)) :
    (∫ ω, patchArmCount z M ω ^ 4 ∂siteLaw p) ≤
      (216*volumeArmConstant K)^4*(M:ℝ)^(4*volumeExponent) := by
  let C := (volumeArmConstant K)^4/((M:ℝ)^armExponent)^4
  have hC : 0 ≤ C := by
    dsimp [C]
    have := (volumeArmConstant_ge_one K).trans' zero_le_one
    positivity
  have hM0 : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have eq : (∫ ω, patchArmCount z M ω ^ 4 ∂siteLaw p) =
      ∫ ω, patchArmCount 0 M ω ^ 4 ∂siteLaw p := by
    calc
      _ = ∫ ω, patchArmCount 0 M (shiftConfig z ω) ^ 4 ∂siteLaw p :=
        integral_congr_ae (Eventually.of_forall fun ω => congrArg (fun x : ℝ => x^4) (patchArmCount_shift z M ω))
      _ = ∫ ω, patchArmCount 0 M ω ^ 4 ∂Measure.map (shiftConfig z) (siteLaw p) :=
        (integral_map (measurePreserving_shiftConfig p z).measurable.aemeasurable
          ((patchArmCount_measurable 0 M).pow_const 4).aestronglyMeasurable).symm
      _ = _ := by rw [(measurePreserving_shiftConfig p z).map_eq]
  rw [eq,patchArmCount_fourth_eq_joint_sum]
  calc
    _ ≤ ∑ x : Fin 4 → boxAround 0 M, C*∑ f : NeighborMap (Fin 4),
        graphWeight (volumeKernel M) (neighborEdges f) x :=
      Finset.sum_le_sum fun x _ => by
        simpa only [C,Fintype.card_fin] using jointPatchArms_le_graph_sum hM p x hK hArm
    _ = C * ∑ f : NeighborMap (Fin 4), ∑ x : Fin 4 → boxAround 0 M,
        graphWeight (volumeKernel M) (neighborEdges f) x := by rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ C * ∑ _f : NeighborMap (Fin 4), (72*(M:ℝ)^2)^4 := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum fun f _ => by
        simpa only [Fintype.card_fin] using unanchoredGraph_sum_le
          (volumeKernel_localSummation M hM) (0 : Fin 4) (neighborEdges f)
          (neighborEdges_loopless f) (neighborEdges_outDegreeOne f)
    _ = (216*volumeArmConstant K)^4*((M:ℝ)^2)^4/((M:ℝ)^armExponent)^4 := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_neighborMap_fin 3,mul_pow]
      dsimp [C]
      norm_num
      ring
    _ = _ := by
      have hR : ((M:ℝ)^2)^4/((M:ℝ)^armExponent)^4 = (M:ℝ)^(4*volumeExponent) := by
        rw [← Real.rpow_natCast ((M:ℝ)^2) 4,← Real.rpow_natCast ((M:ℝ)^armExponent) 4,
          ← Real.rpow_natCast (M:ℝ) 2,← Real.rpow_mul hM0.le,← Real.rpow_mul hM0.le,← Real.rpow_sub hM0]
        congr 1
        norm_num [volumeExponent,armExponent]
      rw [mul_div_assoc,hR]

#print axioms patchArmCount_fourth_moment

end Triangular
end KiwiLean.R404

