import KiwiLean.R404.Dec24GPSPairedProbes
import KiwiLean.R404.Dec24GPSSeparatedBoxPrices
import KiwiLean.R404.Dec24GPSUniformOneArm

/-! The two genuine coarse hits on one global percolation sample cost
two one-arms running to the separation scale. This is the uniformly
normalizable kernel needed by both parts of the L² area comparison. -/
noncomputable section
namespace KiwiLean.R404.GPSOccupation
open Set Filter Real MeasureTheory ProbabilityTheory KiwiLean.R404.Triangular KiwiLean.R398.Arm
open KiwiLean.R404.Triangular.RecordCross
open scoped ENNReal Topology

theorem two_spatial_probe_prices {c p : ℝ} {U : Set Site} (x y : AreaProbe c U)
    (rs : AttachmentRSW p) {D d : ℝ} (rx : 1604*x.scale≤D) (ry : 1604*y.scale≤d)
    (ux : disk D⊆translatedRegion x.center U) (uy : disk d⊆translatedRegion y.center U)
    (sep : Disjoint (disk D) (spatialTarget (y.center-x.center) (disk d))) :
    (siteLaw critical).real (x.boxHit∩y.boxHit)*
      ((p^3*diskProb (50*x.scale))*(p^3*diskProb (50*y.scale)))≤diskProb (D-1)*diskProb (d-1) := by
  let z:=y.center-x.center
  let μ:=siteLaw critical
  let A:=reach (translatedRegion x.center U) (100*x.scale)
  let B:=reach (translatedRegion y.center U) (100*y.scale)
  have ex : x.boxHit=shiftConfig x.center ⁻¹' A:=spatial_wired_coarse _ _ _
  have ey : y.boxHit=shiftConfig y.center ⁻¹' B:=spatial_wired_coarse _ _ _
  have cmp : shiftConfig z ∘ shiftConfig x.center = shiftConfig y.center := by
    funext w v
    change w (x.center+(z+v))=w (y.center+v)
    congr 1
    dsimp only [z];abel
  have E : μ.real (x.boxHit∩y.boxHit)=μ.real (A∩shiftConfig z ⁻¹' B) := by
    rw [ex,ey,←cmp,Set.preimage_comp]
    exact original_joint_wired μ x.center (measurePreserving_shiftConfig critical _)
      (reach_measurable x.dom.1 _) ((measurePreserving_shiftConfig critical z).measurable (reach_measurable y.dom.1 _))
  rw [E]
  exact separated_two_coarse_boxes rs x.scale_pos y.scale_pos rx ry z ux uy sep

theorem coarse_joint_separation_arm {c p d0 : ℝ} (rs : AttachmentRSW p) (pos : 0<d0)
    (sharp : Tendsto (fun r : ℝ=>r^armExponent*diskProb r) atTop (𝓝 d0)) :
    ∃ C : ℝ, 0<C ∧ ∀ {U : Set Site} (x y : AreaProbe c U) {D d : ℝ},
      1604*x.scale≤D → 1604*y.scale≤d → disk D⊆translatedRegion x.center U →
      disk d⊆translatedRegion y.center U → Disjoint (disk D) (spatialTarget (y.center-x.center) (disk d)) →
      x.arm*y.arm*(siteLaw critical).real (x.boxHit∩y.boxHit)≤C*(diskProb (D-1)*diskProb (d-1)) := by
  obtain ⟨K,kp,h⟩:=same_scale_arm_ratio (by norm_num [armExponent]:0≤armExponent) pos sharp
  have pp:0<p^3:=pow_pos rs.pos _
  let C := K^2/(p^3*p^3)
  refine ⟨C,div_pos (sq_pos_of_pos kp) (mul_pos pp pp),?_⟩
  intro U x y D d rx ry ux uy sep
  let P:=(siteLaw critical).real (x.boxHit∩y.boxHit)
  let X:=diskProb (50*x.scale)
  let Y:=diskProb (50*y.scale)
  have orig:=two_spatial_probe_prices x y rs rx ry ux uy sep
  have up : x.arm*y.arm≤(K*X)*(K*Y):=mul_le_mul (h x.scale_pos) (h y.scale_pos)
    (show 0≤y.arm from measureReal_nonneg) (mul_nonneg kp.le measureReal_nonneg)
  have exactScale : (K*X)*(K*Y)*P=C*(P*((p^3*X)*(p^3*Y))) := by
    dsimp only [C]; field_simp [rs.pos.ne']
  calc _ ≤ (K*X)*(K*Y)*P := mul_le_mul_of_nonneg_right up measureReal_nonneg
       _ = C*(P*((p^3*X)*(p^3*Y))) := exactScale
       _ ≤ _ :=mul_le_mul_of_nonneg_left orig (div_nonneg (sq_nonneg _) (mul_nonneg pp.le pp.le))

#print axioms coarse_joint_separation_arm
end KiwiLean.R404.GPSOccupation
end
