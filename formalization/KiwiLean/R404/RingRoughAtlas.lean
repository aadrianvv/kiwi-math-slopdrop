import KiwiLean.R404.RingRoughPortalBracket
import KiwiLean.R398.PolygonRadii

/-! A finite atlas of axial squares covering the physical window.
Its members have small Euclidean diameter in the true complex chart.
The common change of width keeps every wall off the rational grid
and avoids opposite wall ties on every pair of squares. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
open Set Filter MeasureTheory Metric Rim RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom PivotalAngle.Amplitude
open scoped Topology Classical

def flatAxes : ℂ ≃ₜ (ℝ × ℝ) :=
  Homeomorph.trans
    { toFun := KiwiLean.R398.fromComplex
      invFun := asComplex
      left_inv := KiwiLean.R398.asComplex_fromComplex
      right_inv := KiwiLean.R398.fromComplex_asComplex
      continuous_toFun := KiwiLean.R398.isometry_fromComplex.continuous
      continuous_invFun := (Isometry.of_dist_eq asComplex_dist).continuous } nativeAxes

theorem flat_center (N : ℝ) (x : Site) :
    flatAxes (KiwiLean.R398.Arm.center x/(N:ℂ)) = nativeAxes (scaled N x) := by
  change nativeAxes (KiwiLean.R398.fromComplex (KiwiLean.R398.Arm.center x/(N:ℂ))) = _
  rw [div_eq_inv_mul,← Complex.ofReal_inv,KiwiLean.R398.fromComplex_scale,KiwiLean.R398.Arm.center,
    KiwiLean.R398.fromComplex_asComplex]
  rfl

theorem atlas_exists (n : ℕ) :
    ∃ F : Finset Pixel, GenericRaster F ∧ closedBall (0:ℂ) n ⊆ pixelUnion flatAxes F ∧
      ∀ p ∈ F, ∀ x y, flatAxes x ∈ ball p.1 p.2 → flatAxes y ∈ ball p.1 p.2 →
        dist x y < panelStep n := by
  let K := closedBall (0:ℂ) n
  let e := panelStep n/2
  have ep : 0 < e := half_pos (panel_step_pos n)
  have neighborhood (x : K) :
      ∃ b : ℝ, 0 < b ∧ ball (flatAxes x.val) b ⊆ flatAxes '' ball x.val e :=
    isOpen_iff.mp (flatAxes.isOpenMap _ isOpen_ball) _
      (mem_image_of_mem _ (mem_ball_self ep))
  choose b bp sub using neighborhood
  let patch (x : K) := flatAxes ⁻¹' ball (flatAxes x.val) (b x/2)
  obtain ⟨L,cover⟩ := (isCompact_closedBall (0:ℂ) n).elim_finite_subcover patch
    (fun _ => isOpen_ball.preimage flatAxes.continuous)
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (half_pos (bp _))⟩)
  let A := fun x : L => (flatAxes x.val.val,b x.val/2)
  obtain ⟨q,ok,good⟩ := common_regular_pixels A (fun x => half_pos (bp x.val))
    (range (fun q : ℚ => (q:ℝ))) (countable_range _)
  let B := fun x : L => grow q (A x)
  refine ⟨Finset.univ.image B,⟨?_,?_⟩,?_,?_⟩
  · intro j hj
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    exact mul_pos (zero_lt_one.trans ok.1) (half_pos (bp i.val))
  · intro a j hj k hk
    obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
    obtain ⟨t,_,rfl⟩ := Finset.mem_image.mp hk
    exact good a i t
  · intro x hx
    obtain ⟨y,hy,hit⟩ := mem_iUnion₂.mp (cover hx)
    refine mem_iUnion₂.mpr ⟨B ⟨y,hy⟩,Finset.mem_image_of_mem _ (Finset.mem_univ _),?_⟩
    exact ball_subset_ball ((le_mul_iff_one_le_left (half_pos (bp y))).mpr ok.1.le) hit
  intro j hj x y hx hy
  obtain ⟨i,_,rfl⟩ := Finset.mem_image.mp hj
  have close (z : ℂ) (hz : flatAxes z ∈ ball (B i).1 (B i).2) : dist z i.val.val < e := by
    have mag : q*(b i.val/2) ≤ b i.val := by nlinarith only [ok.2,bp i.val]
    obtain ⟨a,ha,eq⟩ := sub i.val (ball_subset_ball mag hz)
    exact flatAxes.injective eq ▸ ha
  have low := close x hx
  have hi := close y hy
  rw [dist_comm y] at hi
  exact (dist_triangle x i.val.val y).trans_lt ((add_lt_add low hi).trans_eq (add_halves _))

#print axioms atlas_exists
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam.Arms
