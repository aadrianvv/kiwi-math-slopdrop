import KiwiLean.R404.TriangularPatchConditioning

/-! R404 §8, (17): the patch at zero uses an anchored tuple test
whose bits are strictly local. Its fourth-moment proxy pays the
extra one-arm factor even though membership in the whole origin
cluster need not be decided inside the patch. -/

noncomputable section

open Set Filter MeasureTheory ProbabilityTheory Finset
open scoped ENNReal Classical Topology BigOperators

namespace KiwiLean.R404.Triangular

def closestArms {ι : Type*} [Nontrivial ι] (x : ι → Site) : Set Config :=
  ⋂ i : {i // 0 < nearestArmRadius x i}, fullPlaneArm (x i.val) (nearestArmRadius x i.val)

theorem measurableSet_closestArms {ι : Type*} [Countable ι] [Nontrivial ι] (x : ι → Site) :
    MeasurableSet (closestArms x) :=
  MeasurableSet.iInter fun i => measurableSet_fullPlaneArm (x i.val) (nearestArmRadius x i.val)

theorem jointOrigin_subset_closestArms {ι : Type*} [Nontrivial ι] (x : ι → Site) :
    jointOrigin x ⊆ closestArms x := fun _ h =>
  mem_iInter.mpr fun i => jointOrigin_subset_nearestArm x i.val h

theorem closestArms_probability {ι : Type*} [Fintype ι] [Nontrivial ι]
    (p : Set.Icc (0:ℝ) 1) (x : ι → Site) :
    (siteLaw p).real (closestArms x) = ∏ i, nearestArmFactor p x i := by
  let J := {i : ι // 0 < nearestArmRadius x i}
  have hD : Pairwise (fun i j : J =>
      Disjoint (boxAround (x i.val) (nearestArmRadius x i.val))
        (boxAround (x j.val) (nearestArmRadius x j.val))) :=
    fun i j h => nearestArmBoxes_disjoint x (fun he => h (Subtype.ext he)) i.property
  have H := fullPlaneArms_iInter_eq_prod p (fun i : J => x i.val) (fun i => nearestArmRadius x i.val) hD
  rw [closestArms,H]
  let f (i : ι) := (siteLaw p).real (fullPlaneArm (x i) (nearestArmRadius x i))
  change (∏ i : J, f i.val) = _
  rw [show (Finset.univ : Finset J) = (Finset.univ : Finset ι).subtype (fun i => 0 < nearestArmRadius x i) by
    ext i; simp,Finset.prod_subtype_eq_prod_filter,Finset.prod_filter]
  rfl

theorem closestArms_reads_box {ι : Type*} [Nontrivial ι] {M : ℕ} (x : ι → boxAround 0 M) :
    EventReads (finite_boxAround 0 (2*M)).toFinset (closestArms (fun j => (x j).val)) := by
  intro a b hab
  apply propext
  let v : ι → Site := fun i => (x i).val
  have hsub (i : ι) :
      (finite_boxAround (v i) (nearestArmRadius v i)).toFinset ⊆
        (finite_boxAround 0 (2*M)).toFinset := by
    intro w hw
    apply (finite_boxAround 0 (2*M)).mem_toFinset.mpr
    have H := (latticeDist_triangle 0 (v i) w).trans (Nat.add_le_add (x i).property
      (((finite_boxAround (v i) (nearestArmRadius v i)).mem_toFinset.mp hw).trans
        (nearestArmRadius_le_of_box v (fun j => (x j).property) i)))
    change latticeDist 0 w ≤ 2*M
    omega
  have hlocal (i : ι) : (a ∈ fullPlaneArm (v i) (nearestArmRadius v i)) ↔
      (b ∈ fullPlaneArm (v i) (nearestArmRadius v i)) :=
    Iff.of_eq (((fullPlaneArm_reads (v i) (nearestArmRadius v i)).mono (hsub i)) hab)
  exact ⟨fun ha => mem_iInter.mpr fun i => (hlocal i.val).mp (mem_iInter.mp ha i),
    fun hb => mem_iInter.mpr fun i => (hlocal i.val).mpr (mem_iInter.mp hb i)⟩

open VolumeGraph in
theorem closestArms_le_graph_sum {M : ℕ} (hM : 0 < M) {ι : Type*}
    [Fintype ι] [Nontrivial ι] [DecidableEq ι] (p : Set.Icc (0:ℝ) 1) (x : ι → boxAround 0 M)
    {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)) :
    (siteLaw p).real (closestArms (fun i => (x i).val)) ≤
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
    _ = ∏ i, nearestArmFactor p u i := closestArms_probability p u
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
def anchoredPatchTest (M : ℕ) (ω : Config) : ℝ :=
  ∑ x : AnchoredAssignment (0:Fin 5) (volumeBoxZero M),
    (closestArms (fun i => (x.val i).val)).indicator (fun _ => (1:ℝ)) ω

theorem anchoredPatchTest_reads (M : ℕ) :
    ReadsSites (finite_boxAround 0 (2*M)).toFinset (anchoredPatchTest M) := by
  intro a b hab
  exact Finset.sum_congr rfl fun x _ => ((closestArms_reads_box x.val).indicator_const 1) hab

theorem anchoredPatchTest_nonneg (M : ℕ) (ω : Config) : 0 ≤ anchoredPatchTest M ω :=
  Finset.sum_nonneg fun _ _ => indicator_nonneg (fun _ _ => zero_le_one) _

theorem anchoredPatchTest_integrable (p : Set.Icc (0:ℝ) 1) (M : ℕ) :
    Integrable (anchoredPatchTest M) (siteLaw p) :=
  integrable_finsetSum _ fun _ _ => (integrable_const 1).indicator (measurableSet_closestArms _)

open VolumeGraph in
theorem truncatedVolume_fourth_le_anchoredPatchTest (M : ℕ) (ω : Config) :
    truncatedVolume (M:ℝ) ω ^ 4 ≤ anchoredPatchTest M ω := by
  let e : (latticeBox (M:ℝ) : Set Site) ≃ (boxAround 0 M : Set Site) :=
    Equiv.subtypeEquivRight fun _ => by rw [latticeBox_nat_eq_boxAround]
  let f : (Fin 4 → latticeBox (M:ℝ)) ≃ (Fin 4 → boxAround 0 M) := Equiv.piCongrRight fun _ => e
  let g : (Fin 4 → boxAround 0 M) ≃ AnchoredAssignment (0:Fin 5) (volumeBoxZero M) :=
    anchoredFinCons 4 (volumeBoxZero M)
  let I (x : Fin 4 → boxAround 0 M) :=
    (jointOrigin (Fin.cons 0 (fun i => (x i).val))).indicator (fun _ => (1:ℝ)) ω
  rw [truncatedVolume_pow_eq_joint_sum]
  simp_rw [← jointOrigin_cons_zero_eq (by decide : 0 < 4)]
  calc
    _ = ∑ x : Fin 4 → boxAround 0 M, I x := by
      exact (f.symm.sum_comp (fun x => (jointOrigin (Fin.cons 0 (fun i => (x i).val))).indicator
        (fun _ => (1:ℝ)) ω)).symm
    _ ≤ _ := by
      unfold anchoredPatchTest
      rw [← g.sum_comp]
      apply Finset.sum_le_sum
      intro x _
      have E : Fin.cons (α := fun _ => Site) 0 (fun i => (x i).val) =
        fun i => (((g x).val i).val) := by
        funext i
        refine Fin.cases ?_ (fun _ => ?_) i <;> rfl
      dsimp only [I]
      rw [E]
      exact indicator_le_indicator_of_subset
        (jointOrigin_subset_closestArms _) (fun _ => zero_le_one) _

def anchoredPatchMomentConstant (K : ℝ) : ℝ :=
  (volumeArmConstant K)^5*(4:ℝ)^5*(72:ℝ)^4

open VolumeGraph in
set_option maxHeartbeats 1200000 in
theorem integral_anchoredPatchTest_le (p : Set.Icc (0:ℝ) 1) {M : ℕ} (hM : 0 < M)
    {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K*(L:ℝ)^(-armExponent)) :
    (∫ ω, anchoredPatchTest M ω ∂siteLaw p) ≤
      anchoredPatchMomentConstant K*(M:ℝ)^(4*volumeExponent-armExponent) := by
  let X := AnchoredAssignment (0:Fin 5) (volumeBoxZero M)
  let Y := NeighborMap (Fin 5)
  let C := (volumeArmConstant K)^5/((M:ℝ)^armExponent)^5
  have hM0 : 0 < (M:ℝ) := Nat.cast_pos.mpr hM
  have hC : 0 ≤ C := div_nonneg (pow_nonneg (zero_le_one.trans (volumeArmConstant_ge_one K)) _) (by positivity)
  have I : (∫ ω, anchoredPatchTest M ω ∂siteLaw p) =
      ∑ x : X, (siteLaw p).real (closestArms (fun i => (x.val i).val)) := by
    unfold anchoredPatchTest
    rw [integral_finsetSum]
    · exact Finset.sum_congr rfl fun x _ => integral_indicator_one (measurableSet_closestArms _)
    · exact fun _ _ => (integrable_const 1).indicator (measurableSet_closestArms _)
  rw [I]
  calc
    _ ≤ ∑ x : X, C*∑ f : Y, graphWeight (volumeKernel M) (neighborEdges f) x.val :=
      Finset.sum_le_sum fun x _ => by simpa only [C,Fintype.card_fin] using (closestArms_le_graph_sum hM p x.val hK hArm)
    _ = C*∑ f : Y, ∑ x : X, graphWeight (volumeKernel M) (neighborEdges f) x.val := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ C*∑ _f : Y, (72*(M:ℝ)^2)^4 := by
      apply mul_le_mul_of_nonneg_left _ hC
      exact Finset.sum_le_sum fun f _ => by
        simpa only [Fintype.card_fin] using anchoredGraph_sum_le (volumeKernel_localSummation M hM)
          (0:Fin 5) (volumeBoxZero M) (neighborEdges f) (neighborEdges_loopless f) (neighborEdges_outDegreeOne f)
    _ = anchoredPatchMomentConstant K*(((M:ℝ)^2)^4/((M:ℝ)^armExponent)^5) := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,card_neighborMap_fin 4,mul_pow]
      dsimp [C,Y,anchoredPatchMomentConstant]
      norm_num
      ring
    _ = _ := by
      congr 1
      rw [← Real.rpow_natCast ((M:ℝ)^2) 4,← Real.rpow_natCast ((M:ℝ)^armExponent) 5,
        ← Real.rpow_natCast (M:ℝ) 2,← Real.rpow_mul hM0.le,← Real.rpow_mul hM0.le,← Real.rpow_sub hM0]
      congr 1
      norm_num [volumeExponent,armExponent]

#print axioms truncatedVolume_fourth_le_anchoredPatchTest
#print axioms integral_anchoredPatchTest_le

end KiwiLean.R404.Triangular

