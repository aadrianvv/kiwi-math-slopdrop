import KiwiLean.R404.TriangularVolumeNearestArms
import KiwiLean.R404.TriangularVolumeKernel

/-! R404 VOLUME (2) at the natural truncation radius: the exact
ordered moment, nearest-neighbor arm product, anchored graph
elimination and number of possible neighbor maps are assembled
into the factorial bound with the correct R-exponent. -/

noncomputable section

open Set Finset MeasureTheory Function
open scoped ENNReal Classical Real BigOperators

namespace KiwiLean.R404.Triangular

open VolumeGraph

abbrev NeighborMap (ι : Type*) := (i : ι) → Without i

def neighborEdges {ι : Type*} [Fintype ι] (f : NeighborMap ι) : Finset (ι × ι) :=
  Finset.univ.image fun i => (i,(f i).val)

theorem neighborEdges_loopless {ι : Type*} [Fintype ι] (f : NeighborMap ι) :
    Loopless (neighborEdges f) := by
  intro e he
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp he
  exact (f i).property.symm

theorem neighborEdges_outDegreeOne {ι : Type*} [Fintype ι] (f : NeighborMap ι) :
    OutDegreeOne (neighborEdges f) := by
  intro i
  apply Finset.card_le_one_iff.mpr
  intro e d he hd
  obtain ⟨he,h₁⟩ := Finset.mem_filter.mp he
  obtain ⟨hd,h₂⟩ := Finset.mem_filter.mp hd
  obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp he
  obtain ⟨j',_,rfl⟩ := Finset.mem_image.mp hd
  change j = i at h₁
  change j' = i at h₂
  subst j; subst j'; rfl

theorem card_neighborMap_fin (m : ℕ) [DecidableEq (Fin (m+1))] :
    Fintype.card (NeighborMap (Fin (m+1))) = m^(m+1) := by
  rw [Fintype.card_pi]
  simp [card_without]

theorem latticeBox_nat_eq_boxAround (M : ℕ) : latticeBox (M : ℝ) = boxAround 0 M := by
  ext x
  change (siteRadius x : ℝ) ≤ M ↔ siteRadius (x-0) ≤ M
  rw [sub_zero,Nat.cast_le]

def volumeBoxZero (M : ℕ) : boxAround 0 M :=
  ⟨0,by change latticeDist 0 0 ≤ M; rw [latticeDist_self]; omega⟩

def anchoredFinCons {β : Type*} (m : ℕ) (b : β) :
    (Fin m → β) ≃ {x : Fin (m+1) → β // x 0 = b} where
  toFun x := ⟨Fin.cons b x,by rw [Fin.cons_zero]⟩
  invFun x := Fin.tail x.val
  left_inv x := by funext i; rfl
  right_inv x := by
    apply Subtype.ext
    funext i
    exact Fin.cases x.property.symm (fun _ => rfl) i

theorem integral_truncatedVolume_pow_eq_anchored_box_sum (M : ℕ) {m : ℕ} (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) :
    (∫ ω, truncatedVolume (M : ℝ) ω ^ m ∂siteLaw p) =
      ∑ x : AnchoredAssignment (0 : Fin (m+1)) (volumeBoxZero M),
        (siteLaw p).real (jointOrigin (fun i => (x.val i).val)) := by
  let e : (latticeBox (M : ℝ) : Set Site) ≃ (boxAround 0 M : Set Site) :=
    Equiv.subtypeEquivRight fun y => by rw [latticeBox_nat_eq_boxAround]
  let f : (Fin m → latticeBox (M : ℝ)) ≃ (Fin m → boxAround 0 M) :=
    Equiv.piCongrRight fun _ => e
  let g : (Fin m → boxAround 0 M) ≃ AnchoredAssignment (0 : Fin (m+1)) (volumeBoxZero M) :=
    anchoredFinCons m (volumeBoxZero M)
  rw [integral_truncatedVolume_pow_eq_anchored_sum (M : ℝ) hm p]
  calc
    _ = ∑ x : Fin m → boxAround 0 M, (siteLaw p).real (jointOrigin (Fin.cons 0 (fun i => (x i).val))) :=
      (f.symm.sum_comp (fun x => (siteLaw p).real (jointOrigin (Fin.cons 0 (fun i => (x i).val))))).symm
    _ = _ := by
      rw [← g.sum_comp]
      apply Finset.sum_congr rfl
      intro x _
      congr 2
      funext i
      refine Fin.cases ?_ (fun j => ?_) i
      · change Fin.cons (α := fun _ => Site) 0 (fun j => (x j).val) 0 = (Fin.cons (α := fun _ => ↥(boxAround 0 M)) (volumeBoxZero M) x 0).val
        simp only [Fin.cons_zero]
        rfl
      · change Fin.cons (α := fun _ => Site) 0 (fun k => (x k).val) j.succ = (Fin.cons (α := fun _ => ↥(boxAround 0 M)) (volumeBoxZero M) x j.succ).val
        simp only [Fin.cons_succ]

theorem graphWeight_neighborEdges_eq {M : ℕ} {ι : Type*} [Fintype ι] [Nontrivial ι]
    (x : ι → boxAround 0 M) (f : NeighborMap ι)
    (hf : ∀ i, latticeDist (x i).val (x (f i).val).val = nearestLatticeDist (fun j => (x j).val) i) :
    graphWeight (volumeKernel M) (neighborEdges f) x =
      ((M : ℝ)^armExponent)^Fintype.card ι *
        ∏ i, (1+(nearestLatticeDist (fun j => (x j).val) i : ℝ))^(-armExponent) := by
  unfold graphWeight neighborEdges
  rw [Finset.prod_image (fun _ _ _ _ he => congrArg Prod.fst he)]
  simp_rw [volumeKernel,hf]
  rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

def volumeArmConstant (K : ℝ) : ℝ := max K 1 * (8 : ℝ)^armExponent

theorem volumeArmConstant_ge_one (K : ℝ) : 1 ≤ volumeArmConstant K := by
  have ha : 0 ≤ armExponent := by norm_num [armExponent]
  unfold volumeArmConstant
  exact (Real.one_le_rpow (by norm_num) ha).trans
    (le_mul_of_one_le_left (by positivity) (le_max_right _ _))


theorem nearestArmRadius_le_half_of_box {ι : Type*} [Nontrivial ι] {M : ℕ}
    (x : ι → boxAround 0 M) (i : ι) :
    nearestArmRadius (fun j => (x j).val) i ≤ M/2 := by
  obtain ⟨j,_,hj⟩ := exists_nearestLatticeDist (fun j => (x j).val) i
  have ha : latticeDist (x i).val 0 ≤ M := by rw [latticeDist_comm]; exact (x i).property
  have hb : latticeDist 0 (x j).val ≤ M := (x j).property
  have h := latticeDist_triangle (x i).val 0 (x j).val
  change latticeDist (x i).val (x j).val = nearestLatticeDist (fun j => (x j).val) i at hj
  rw [hj] at h
  unfold nearestArmRadius
  omega

theorem jointOrigin_measure_le_nearest_weight_half {ι : Type*} [Fintype ι] [Nontrivial ι] {M : ℕ}
    (p : Set.Icc (0 : ℝ) 1) (x : ι → boxAround 0 M)
    {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) :
    (siteLaw p).real (jointOrigin (fun i => (x i).val)) ≤
      (volumeArmConstant K) ^ Fintype.card ι *
        ∏ i, (1+(nearestLatticeDist (fun j => (x j).val) i : ℝ))^(-armExponent) := by
  let u := fun i : ι => (x i).val
  refine (jointOrigin_measure_le_prod_nearestArm p u).trans ?_
  have hF (i : ι) : nearestArmFactor p u i ≤ volumeArmConstant K *
      (1+(nearestLatticeDist u i : ℝ))^(-armExponent) := by
    refine nearestArmFactor_le_weight p u i hK fun h => ?_
    rw [fullPlaneArm_measureReal_eq_origin,origin_fullPlaneArm_eq_radius h]
    exact hArm _ h (nearestArmRadius_le_half_of_box x i)
  calc
    _ ≤ ∏ i, volumeArmConstant K * (1+(nearestLatticeDist u i : ℝ))^(-armExponent) :=
      Finset.prod_le_prod₀ (fun i _ => by unfold nearestArmFactor; split_ifs <;> positivity) fun i _ => hF i
    _ = _ := by rw [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ]

theorem jointOrigin_measure_le_normalized_graph_sum {M : ℕ} (hM : 0 < M) {ι : Type*}
    [Fintype ι] [Nontrivial ι] (p : Set.Icc (0 : ℝ) 1) (x : ι → boxAround 0 M)
    {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) :
    (siteLaw p).real (jointOrigin (fun i => (x i).val)) ≤
      ((volumeArmConstant K)^Fintype.card ι / ((M : ℝ)^armExponent)^Fintype.card ι) *
        ∑ f : NeighborMap ι, graphWeight (volumeKernel M) (neighborEdges f) x := by
  let f : NeighborMap ι := fun i =>
    ⟨(exists_nearestLatticeDist (fun j => (x j).val) i).choose,
      (exists_nearestLatticeDist (fun j => (x j).val) i).choose_spec.1⟩
  have hf (i : ι) : latticeDist (x i).val (x (f i).val).val =
      nearestLatticeDist (fun j => (x j).val) i :=
    (exists_nearestLatticeDist (fun j => (x j).val) i).choose_spec.2
  have hGraph := graphWeight_neighborEdges_eq x f hf
  let C := (volumeArmConstant K)^Fintype.card ι
  let D := ((M : ℝ)^armExponent)^Fintype.card ι
  have hD : 0 < D := by dsimp [D]; positivity
  have hC : 0 ≤ C := pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (volumeArmConstant_ge_one K)) _
  have h := jointOrigin_measure_le_nearest_weight_half p x hK hArm
  change _ ≤ C/D * _
  refine h.trans ?_
  have he : C/D * graphWeight (volumeKernel M) (neighborEdges f) x =
      C * ∏ i, (1+(nearestLatticeDist (fun j => (x j).val) i : ℝ))^(-armExponent) := by
    rw [hGraph]
    change C/D * (D * _) = _
    field_simp
  change C * (∏ i, (1+(nearestLatticeDist (fun j => (x j).val) i : ℝ))^(-armExponent)) ≤ _
  rw [← he]
  exact mul_le_mul_of_nonneg_left (Finset.single_le_sum
    (fun f' _ => graphWeight_nonneg (volumeKernel_localSummation M hM) (neighborEdges f') x)
    (Finset.mem_univ f)) (div_nonneg hC hD.le)

theorem integral_truncatedVolume_pow_le_graph_bound {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) :
    (∫ ω, truncatedVolume (M : ℝ) ω ^ m ∂siteLaw p) ≤
      ((volumeArmConstant K)^(m+1) / ((M : ℝ)^armExponent)^(m+1)) *
        ((m : ℝ)^(m+1) * (72*(M : ℝ)^2)^m) := by
  let _ : DecidableEq (Fin (m+1)) := Classical.decEq _
  let _ : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  let X := AnchoredAssignment (0 : Fin (m+1)) (volumeBoxZero M)
  let Y := NeighborMap (Fin (m+1))
  let C := (volumeArmConstant K)^(m+1) / ((M : ℝ)^armExponent)^(m+1)
  have hC : 0 ≤ C := div_nonneg (pow_nonneg ((by norm_num : (0 : ℝ) ≤ 1).trans (volumeArmConstant_ge_one K)) _)
    (by positivity)
  rw [integral_truncatedVolume_pow_eq_anchored_box_sum M hm p]
  calc
    _ ≤ ∑ x : X, C * ∑ f : Y, graphWeight (volumeKernel M) (neighborEdges f) x.val :=
      Finset.sum_le_sum fun x _ => by
        simpa only [C,Fintype.card_fin] using jointOrigin_measure_le_normalized_graph_sum hM p x.val hK hArm
    _ = C * ∑ f : Y, ∑ x : X, graphWeight (volumeKernel M) (neighborEdges f) x.val := by
      rw [← Finset.mul_sum,Finset.sum_comm]
    _ ≤ C * ∑ _f : Y, (72*(M : ℝ)^2)^m := by
      apply mul_le_mul_of_nonneg_left _ hC
      apply Finset.sum_le_sum
      intro f _
      have h := anchoredGraph_sum_le (volumeKernel_localSummation M hM) (0 : Fin (m+1))
        (volumeBoxZero M) (neighborEdges f) (neighborEdges_loopless f) (neighborEdges_outDegreeOne f)
      simpa only [Fintype.card_fin,Nat.add_sub_cancel] using h
    _ = _ := by
      have hY : Fintype.card Y = m^(m+1) := card_neighborMap_fin m
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,hY,Nat.cast_pow]

theorem pow_succ_le_exp_factorial (m : ℕ) :
    (m : ℝ)^(m+1) ≤ (2*Real.exp 1)^m * (m.factorial : ℝ) := by
  have hm := Real.pow_div_factorial_le_exp (m : ℝ) (Nat.cast_nonneg (α := ℝ) m) m
  have hm' := (div_le_iff₀ (by exact_mod_cast m.factorial_pos : (0 : ℝ) < m.factorial)).mp hm
  have hpow : (m : ℝ) ≤ (2 : ℝ)^m := by exact_mod_cast m.lt_two_pow_self.le
  calc
    _ = (m : ℝ) * (m : ℝ)^m := by rw [pow_succ,mul_comm]
    _ ≤ (2 : ℝ)^m * (Real.exp (m : ℝ) * (m.factorial : ℝ)) :=
      mul_le_mul hpow hm' (by positivity) (by positivity)
    _ = _ := by rw [mul_pow,← Real.exp_nat_mul,mul_one,mul_assoc]

def latticeVolumeMomentConstant (K : ℝ) : ℝ := 144 * Real.exp 1 * (volumeArmConstant K)^2

/-- VOLUME (2) before the simple outer K R scaling: a factorial
bound with the exact natural truncation-radius power d*m-a. -/
theorem integral_truncatedVolume_pow_le_factorial {M m : ℕ} (hM : 0 < M) (hm : 0 < m)
    (p : Set.Icc (0 : ℝ) 1) {K : ℝ} (hK : 0 ≤ K)
    (hArm : ∀ L : ℕ, 0 < L → L ≤ M/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ K * (L : ℝ)^(-armExponent)) :
    (∫ ω, truncatedVolume (M : ℝ) ω ^ m ∂siteLaw p) ≤
      (latticeVolumeMomentConstant K)^m * (m.factorial : ℝ) *
        (M : ℝ)^(volumeExponent*(m : ℝ)-armExponent) := by
  have hM' : (0 : ℝ) < M := by exact_mod_cast hM
  have hPow₁ : (volumeArmConstant K)^(m+1) ≤ (volumeArmConstant K)^(2*m) :=
    pow_le_pow_right₀ (volumeArmConstant_ge_one K) (by omega)
  have he₁ : ((M : ℝ)^armExponent)^(m+1) =
      (M : ℝ)^(armExponent*((m+1 : ℕ) : ℝ)) := by rw [Real.rpow_mul hM'.le,Real.rpow_natCast]
  have he₂ : ((M : ℝ)^2)^m = (M : ℝ)^(2*(m : ℝ)) := by
    rw [Real.rpow_mul hM'.le,Real.rpow_natCast,Real.rpow_two]
  have hCalc : (M : ℝ)^(2*(m : ℝ)) / (M : ℝ)^(armExponent*((m+1 : ℕ) : ℝ)) =
      (M : ℝ)^(volumeExponent*(m : ℝ)-armExponent) := by
    rw [← Real.rpow_sub hM']
    congr 1
    push_cast
    unfold armExponent volumeExponent
    ring
  refine (integral_truncatedVolume_pow_le_graph_bound hM hm p hK hArm).trans ?_
  calc
    _ ≤ ((volumeArmConstant K)^(2*m) / ((M : ℝ)^armExponent)^(m+1)) *
        (((2*Real.exp 1)^m * (m.factorial : ℝ)) * (72*(M : ℝ)^2)^m) :=
      mul_le_mul (div_le_div_of_nonneg_right hPow₁ (by positivity))
        (mul_le_mul_of_nonneg_right (pow_succ_le_exp_factorial m) (by positivity))
        (by positivity) (by positivity [volumeArmConstant_ge_one K])
    _ = (latticeVolumeMomentConstant K)^m * (m.factorial : ℝ) *
        ((M : ℝ)^(2*(m : ℝ)) / (M : ℝ)^(armExponent*((m+1 : ℕ) : ℝ))) := by
      have hConst : (latticeVolumeMomentConstant K)^m =
          (72 : ℝ)^m * (2*Real.exp 1)^m * ((volumeArmConstant K)^2)^m := by
        unfold latticeVolumeMomentConstant
        rw [show 144 * Real.exp 1 * volumeArmConstant K ^ 2 =
          72*(2*Real.exp 1)*volumeArmConstant K^2 by ring,mul_pow,mul_pow]
      rw [he₁,mul_pow (72 : ℝ),he₂,pow_mul (volumeArmConstant K) 2 m,hConst]
      ring
    _ = _ := by rw [hCalc]

#print axioms integral_truncatedVolume_pow_eq_anchored_box_sum
#print axioms integral_truncatedVolume_pow_le_graph_bound
#print axioms integral_truncatedVolume_pow_le_factorial

end KiwiLean.R404.Triangular
