import KiwiLean.R404.Dec24GPSAllArmLengths
import KiwiLean.R404.Dec24GPSMicroscopicFirstMoment
import KiwiLean.R404.Dec23EuclideanMaxRadius

/-! The near-diagonal part of the second moment in the original GPS
cluster-area construction. The two sites need not lie in the same open
component: their separate arms in disjoint subboxes suffice. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open KiwiLean.R398.Arm.Transform.Stop.Peel.PrimitiveTile
open KiwiLean.R404.Triangular.AreaAmplitude
open scoped ENNReal NNReal Topology BigOperators Classical

theorem reach_axial_scale_of_shifted_euclidean {r : ℝ} {n : ℕ} (size : 2*(n:ℝ)≤r)
    (z : Site) {w : Config} (h : EuclideanArm r (shiftConfig z w)) : w∈fullPlaneArm z n := by
  rw [fullPlaneArm_eq_preimage_shift]
  obtain ⟨y,path,rad⟩ := h
  refine ⟨y,?_,mem_originCluster_iff_walk.mp path⟩
  rw [latticeDist,sub_zero]
  exact_mod_cast (show (n:ℝ) ≤ (siteRadius y:ℝ) by
    linarith only [size,rad,euclideanRadius_le_two_siteRadius y])

def rawGPSJoint (o : ℂ) (B : ℝ) (x y : Site) : Set ArmLabels :=
  {u | occupiedCircleGate o B (shortcutThresholdConfig critical u) x ∧
       occupiedCircleGate o B (shortcutThresholdConfig critical u) y}

theorem two_gps_sites_price {o : ℂ} {B : ℝ} (large : 4≤B) {x y : Site}
    (cx : dist (center x) o ≤ B/4) (cy : dist (center y) o ≤ B/4)
    {L : ℕ} (scale : 4*(L:ℝ)≤B) (close : latticeDist x y ≤ L)
    {K : ℝ} (K0 : 0≤K) (arms : ∀z : Site, ∀ n : ℕ, 0<n →
       (siteLaw critical).real (fullPlaneArm z n) ≤ K * (n:ℝ)^(-armExponent)) :
    shortcutUniformProduct.real (rawGPSJoint o B x y) ≤
      armPairConstant K * (1+(latticeDist x y:ℝ))^(-(2*armExponent)) := by
  let C := fullPlaneArm x L ∩ fullPlaneArm y L
  have E : rawGPSJoint o B x y ⊆ shortcutThresholdConfig critical ⁻¹' C := by
    intro w hw
    have d : 2*(L:ℝ)≤B/2 := by linarith only [scale]
    exact ⟨reach_axial_scale_of_shifted_euclidean d x (inner_circle_forces_arm large cx critical w hw.1),
      reach_axial_scale_of_shifted_euclidean d y (inner_circle_forces_arm large cy critical w hw.2)⟩
  have eq := (measurePreserving_shortcutThresholdConfig critical).measureReal_preimage
    ((measurableSet_fullPlaneArm x L).inter (measurableSet_fullPlaneArm y L)).nullMeasurableSet
  exact ((measureReal_mono E (measure_ne_top _ _)).trans_eq eq).trans
    (fullPlaneArm_pair_decay critical K0 x y L ((Nat.div_le_self _ 4).trans close)
      (fun z n np _ => arms z n np))

def gpsDiagonalSum (I W : Finset Site) (o : ℂ) (B : ℝ) (L : ℕ) : ℝ :=
  ∑ x∈I,∑ y∈W.filter (fun y => latticeDist x y ≤ L),shortcutUniformProduct.real (rawGPSJoint o B x y)

theorem gps_near_diagonal_sum {K : ℝ} (K0 : 0≤K) (arms : ∀z : Site, ∀ n : ℕ, 0<n →
    (siteLaw critical).real (fullPlaneArm z n) ≤ K * (n:ℝ)^(-armExponent))
    (I W : Finset Site) (o : ℂ) {B : ℝ} (large : 4≤B) {L : ℕ} (scale : 4*(L:ℝ)≤B)
    (ix : ∀ x∈I, dist (center x) o≤B/4) (iy : ∀ y∈W, dist (center y) o≤B/4) :
    gpsDiagonalSum I W o B L ≤ (I.card:ℝ)*(armPairConstant K*(8*((L:ℝ)+1)^(2-2*armExponent))) := by
  unfold gpsDiagonalSum
  have step (x : Site) (hx : x∈I) :
      ∑ y∈W.filter (fun y => latticeDist x y≤L), shortcutUniformProduct.real (rawGPSJoint o B x y) ≤
        armPairConstant K*(8*((L:ℝ)+1)^(2-2*armExponent)) := by
    let A := W.filter (fun y => latticeDist x y≤L)
    calc
      _ ≤ ∑ y∈A, armPairConstant K*(1+(latticeDist x y:ℝ))^(-(2*armExponent)) :=
        Finset.sum_le_sum (fun y h => two_gps_sites_price large (ix x hx) (iy y (Finset.mem_filter.mp h).1)
          scale (Finset.mem_filter.mp h).2 K0 arms)
      _ = armPairConstant K * ∑ y∈A,(1+(latticeDist x y:ℝ))^(-(2*armExponent)) := by rw [Finset.mul_sum]
      _ ≤ _ := mul_le_mul_of_nonneg_left (lattice_decay_sum_le _ x L (fun _ hy => (Finset.mem_filter.mp hy).2))
        (armPairConstant_pos _).le
  exact (Finset.sum_le_sum (fun x hx => step x hx)).trans_eq (by simp)

theorem original_gps_diagonal_price {c : ℝ} (box : Tendsto (fun r : ℝ => r^armExponent*gpsAreaBox r) atTop (𝓝 c)) :
    ∃ C : ℝ, 0<C ∧ ∀ (I W : Finset Site) (o : ℂ) {B R δ : ℝ}, 4≤B → 0<R → 0≤δ →
      ∀ {L : ℕ}, 4*(L:ℝ)≤B → (L:ℝ)+1≤δ*R →
      (∀ x∈I, dist (center x) o≤B/4) → (∀ y∈W, dist (center y) o≤B/4) →
       (R^(-volumeExponent))^2 * gpsDiagonalSum I W o B L ≤ (I.card:ℝ)/R^2*C*δ^(2-2*armExponent) := by
  obtain ⟨K,K0,arms⟩ := critical_axial_majorant_from_gps box
  refine ⟨armPairConstant K*8,mul_pos (armPairConstant_pos _) (by norm_num),?_⟩
  intro I W o B R δ large rp δp L middle size ix iy
  have m := gps_near_diagonal_sum K0 arms I W o large middle ix iy
  have po := Real.rpow_le_rpow (by positivity : 0≤(L:ℝ)+1) size (by norm_num [armExponent]: 0≤2-2*armExponent)
  rw [Real.mul_rpow δp rp.le] at po
  have e : R^(-volumeExponent)*R^(-volumeExponent)*R^(2-2*armExponent)=1/R^2 := by
    rw [←Real.rpow_add rp,←Real.rpow_add rp,show -volumeExponent + -volumeExponent + (2-2*armExponent)=-(2:ℝ) by norm_num [volumeExponent,armExponent],Real.rpow_neg rp.le,Real.rpow_two,one_div]
  calc
    _ ≤ (R^(-volumeExponent))^2*((I.card:ℝ)*(armPairConstant K*(8*((L:ℝ)+1)^(2-2*armExponent)))) :=
      mul_le_mul_of_nonneg_left m (sq_nonneg _)
    _ ≤ (R^(-volumeExponent))^2*((I.card:ℝ)*(armPairConstant K*(8*(δ^(2-2*armExponent)*R^(2-2*armExponent))))) :=
      mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_left po (by norm_num)) (armPairConstant_pos _).le) (Nat.cast_nonneg _)) (sq_nonneg _)
    _ = _ := by
      calc
        _ = (I.card:ℝ)*(armPairConstant K*8)*δ^(2-2*armExponent)*(R^(-volumeExponent)*R^(-volumeExponent)*R^(2-2*armExponent)) := by ring
        _ = _ := by rw [e];ring

#print axioms original_gps_diagonal_price
end KiwiLean.R404.Triangular.RecordCross
end
