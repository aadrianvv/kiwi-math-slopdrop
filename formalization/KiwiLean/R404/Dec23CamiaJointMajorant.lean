import KiwiLean.R404.TriangularContinuumGraphFatou

/-! Uniform integrable domination for the whole-plane critical multipoint
densities. All intermediate trajectories may leave the observation box;
only the chosen points themselves are confined to the box. The comparison uses (1 + lattice distance) before
division by the scale, so repeated rounded sites are included. -/

noncomputable section

open Set Filter MeasureTheory Finset Function
open scoped ENNReal Classical Real BigOperators Topology

namespace KiwiLean.R404.Triangular

open VolumeGraph

def wholePlaneMajorantConst (A : ℝ) : ℝ := volumeArmConstant A * 2^armExponent

theorem wholePlaneMajorantConst_nonneg (A : ℝ) : 0 ≤ wholePlaneMajorantConst A :=
  mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (volumeArmConstant_ge_one _)) (by positivity)

private theorem round_pair_weight_le {R : ℝ} (hR : 0 < R)
    {z w : ℝ×ℝ} (hd : z ≠ w) :
    R^armExponent*(1+(latticeDist (latticeFloorSite R z) (latticeFloorSite R w):ℝ))^(-armExponent)
      ≤ (2:ℝ)^armExponent*(dist z w)^(-armExponent) := by
  let l := 1+(latticeDist (latticeFloorSite R z) (latticeFloorSite R w):ℝ)
  have hl : 0 < l := by dsimp [l]; positivity
  have ha : 0 ≤ armExponent := by norm_num [armExponent]
  have h := dist_coordinates_le_rounding hR z w
  have hd' := dist_pos.mpr hd
  have H := Real.rpow_le_rpow_of_nonpos hd' h (neg_nonpos.mpr ha)
  change (2*(l/R))^(-armExponent) ≤ _ at H
  rw [Real.mul_rpow (by norm_num : (0:ℝ)≤2) (by positivity),
    Real.rpow_neg (by norm_num : (0:ℝ)≤2),Real.div_rpow hl.le hR.le,
    Real.rpow_neg hR.le,div_inv_eq_mul] at H
  have H' := mul_le_mul_of_nonneg_left H (by positivity : 0 ≤ (2:ℝ)^armExponent)
  rw [← mul_assoc,mul_inv_cancel₀ (by positivity),one_mul,mul_comm (l^(-armExponent))] at H'
  exact H'

private theorem norm_le_cutoff_envelope_box {R K : ℝ} (hR : 1 ≤ R) {B : ℕ}
    (hB : euclideanCutoffBoxScale K+1 ≤ (B:ℝ)) {z : ℝ×ℝ}
    (hz : latticeFloorSite R z ∈ latticeBox (euclideanCutoffBoxScale K*R)) :
    ‖z‖ ≤ (B:ℝ) := by
  have hRp : 0 < R := by linarith only [hR]
  have hL : ‖roundedCoordinates R z‖ ≤ euclideanCutoffBoxScale K := by
    unfold roundedCoordinates
    rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (inv_nonneg.mpr hRp.le),norm_latticeCoordinates,
      ← div_eq_inv_mul,div_le_iff₀ hRp]
    exact hz
  have h' := dist_triangle z (roundedCoordinates R z) 0
  rw [dist_zero_right,dist_zero_right,dist_comm z (roundedCoordinates R z)] at h'
  have H := dist_roundedCoordinates_le hRp z
  have Hd : 1/R ≤ 1 := (div_le_iff₀ hRp).mpr (by simpa only [one_mul] using hR)
  linarith only [h',H,hL,Hd,hB]

private theorem majorant_nonneg {m B : ℕ} {C : ℝ} (hC : 0 ≤ C) (y : Fin m → ℝ×ℝ) :
    0 ≤ continuumNeighborMajorant B C y :=
  indicator_nonneg (fun z _ => mul_nonneg (pow_nonneg hC _) (Finset.sum_nonneg fun _ _ =>
    continuumGraphWeight_nonneg _ z)) y

private theorem graphWeight_neighborEdges_expand {ι β : Type*} [Fintype ι]
    (W : β → β → ℝ) (x : ι → β) (f : NeighborMap ι) :
    graphWeight W (neighborEdges f) x = ∏ i, W (x i) (x (f i).val) := by
  unfold graphWeight neighborEdges
  rw [Finset.prod_image (fun _ _ _ _ he => congrArg Prod.fst he)]

def wholePlaneJointStep (p:Set.Icc (0:ℝ) 1) (R K:ℝ) (m:ℕ) : (Fin m→ℝ×ℝ)→ℝ :=
  latticeTupleStep R (euclideanCutoffBoxScale K*R) m (fun x=>R^(armExponent*((m+1:ℕ):ℝ))*(siteLaw p).real (jointOrigin (Fin.cons 0 x)))

theorem wholePlaneJointStep_le_majorant (p : Set.Icc (0 : ℝ) 1) {R K : ℝ}
    (hR : 1 ≤ R) {m : ℕ} (hm : 0 < m) {B : ℕ}
    (hB : euclideanCutoffBoxScale K + 1 ≤ (B:ℝ)) {A : ℝ} (hA : 0 ≤ A)
    (hArm : ∀ L : ℕ, 0 < L → (L:ℝ) ≤ (euclideanCutoffBoxScale K*R)/2 →
      (siteLaw p).real {ω | (L : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(L:ℝ)^(-armExponent))
    {y : Fin m → ℝ×ℝ} (hInj : Injective (Fin.cons (0:ℝ×ℝ) y)) :
    wholePlaneJointStep p R K m y ≤
      continuumNeighborMajorant B (wholePlaneMajorantConst A) y := by
  let L := euclideanCutoffBoxScale K*R
  let M := ⌊L⌋₊
  let z : Fin (m+1) → ℝ×ℝ := Fin.cons 0 y
  let x : Fin m → Site := fun i => latticeFloorSite R (y i)
  let u : Fin (m+1) → Site := Fin.cons 0 x
  have hRp : 0 < R := by linarith only [hR]
  have hL : 0 ≤ L := mul_nonneg ((by norm_num : (0:ℝ) ≤ 1).trans (le_max_left _ _)) hRp.le
  let _ : Nontrivial (Fin (m+1)) := Fin.nontrivial_iff_two_le.mpr (by omega)
  by_cases hb : ∀ i, x i ∈ latticeBox L
  swap
  · rw [wholePlaneJointStep,latticeTupleStep_eq_floor hRp,ite_eq_right hb]
    exact majorant_nonneg (wholePlaneMajorantConst_nonneg A) y
  have hBmem : y ∈ coordinateTupleBox B m := fun i =>
    norm_le_cutoff_envelope_box hR hB (hb i)
  have hNatB (i : Fin (m+1)) : u i ∈ boxAround 0 M := by
    have H : latticeBox L = boxAround 0 M :=
      (latticeBox_eq_latticeBox_natFloor hL).trans (latticeBox_nat_eq_boxAround M)
    rw [← H]
    refine Fin.cases ?_ (fun j => ?_) i
    · change Fin.cons (α := fun _ => Site) 0 x 0 ∈ _
      rw [Fin.cons_zero]
      simpa only [latticeBox,mem_ofPred_eq,siteRadius,Prod.fst_zero,Prod.snd_zero,Int.natAbs_zero,max_self,
        Nat.cast_zero] using hL
    · exact hb j
  let v (i : Fin (m+1)) : boxAround 0 M := ⟨u i,hNatB i⟩
  have hArm' (r : ℕ) (hr : 0 < r) (hrM : r ≤ M/2) :
      (siteLaw p).real {ω | (r : ℝ≥0∞) ≤ clusterRadius ω} ≤ A*(r:ℝ)^(-armExponent) := by
    apply hArm r hr
    apply (le_div_iff₀ (by norm_num : (0:ℝ)<2)).mpr
    have H : (r:ℝ)*2 ≤ (M:ℝ) := by exact_mod_cast (show r*2≤M by omega)
    exact H.trans (Nat.floor_le hL)
  have hProb : (siteLaw p).real (jointOrigin u) ≤
      (volumeArmConstant A)^(m+1)* ∏ i, (1+(nearestLatticeDist u i:ℝ))^(-armExponent) :=
    by simpa only [v,Fintype.card_fin] using jointOrigin_measure_le_nearest_weight_half p v hA hArm'
  let f : NeighborMap (Fin (m+1)) := fun i =>
    ⟨(exists_nearestLatticeDist u i).choose,(exists_nearestLatticeDist u i).choose_spec.1⟩
  have hu (i : Fin (m+1)) : u i = latticeFloorSite R (z i) := by
    refine Fin.cases ?_ (fun j => ?_) i
    · simp [u,z,latticeFloorSite_zero]
    · rfl
  have hFac (i : Fin (m+1)) :
      R^armExponent*(volumeArmConstant A*(1+(nearestLatticeDist u i:ℝ))^(-armExponent))
        ≤ wholePlaneMajorantConst A*(dist (z i) (z (f i).val))^(-armExponent) := by
    have hf : latticeDist (u i) (u (f i).val) = nearestLatticeDist u i :=
      (exists_nearestLatticeDist u i).choose_spec.2
    have h := round_pair_weight_le hRp (fun he => (f i).property (hInj he).symm)
    rw [← hu,← hu,hf] at h
    have hV : 0 ≤ volumeArmConstant A := (by norm_num : (0:ℝ)≤1).trans (volumeArmConstant_ge_one A)
    have H := mul_le_mul_of_nonneg_left h hV
    unfold wholePlaneMajorantConst
    convert H using 1 <;> ring
  rw [wholePlaneJointStep,latticeTupleStep_eq_floor hRp,ite_eq_left hb,continuumNeighborMajorant,indicator_of_mem hBmem]
  change R^(armExponent*((m+1:ℕ):ℝ))*(siteLaw p).real (jointOrigin u) ≤ _
  calc
    _ ≤ R^(armExponent*((m+1:ℕ):ℝ))*((volumeArmConstant A)^(m+1)*
          ∏ i, (1+(nearestLatticeDist u i:ℝ))^(-armExponent)) :=
      mul_le_mul_of_nonneg_left hProb (by positivity)
    _ = ∏ i, R^armExponent*(volumeArmConstant A*(1+(nearestLatticeDist u i:ℝ))^(-armExponent)) := by
      simp only [Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
        Real.rpow_mul hRp.le,Real.rpow_natCast]
    _ ≤ ∏ i, wholePlaneMajorantConst A * (dist (z i) (z (f i).val))^(-armExponent) := by
      refine Finset.prod_le_prod₀ (fun i _ => mul_nonneg (by positivity) ?_) fun i _ => hFac i
      exact mul_nonneg ((by norm_num : (0:ℝ)≤1).trans (volumeArmConstant_ge_one A)) (by positivity)
    _ = (wholePlaneMajorantConst A)^(m+1)*continuumGraphWeight (neighborEdges f) y := by
      unfold continuumGraphWeight
      rw [graphWeight_neighborEdges_expand,Finset.prod_mul_distrib,Finset.prod_const,
        Finset.card_univ,Fintype.card_fin]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (Finset.single_le_sum (fun f' _ => continuumGraphWeight_nonneg (neighborEdges f') y) (Finset.mem_univ f))
      (pow_nonneg (wholePlaneMajorantConst_nonneg A) _)

#print axioms wholePlaneJointStep_le_majorant

end KiwiLean.R404.Triangular

