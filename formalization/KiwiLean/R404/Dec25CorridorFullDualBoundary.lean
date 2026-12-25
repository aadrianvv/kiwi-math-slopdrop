import KiwiLean.R404.Dec25CorridorUniformFrontier
import KiwiLean.R404.Dec25CorridorExposedEdges
import Mathlib.Topology.MetricSpace.HausdorffDistance

/-! The *actual full exposed dual sides*, not an auxiliary sample of
centers, converge in Hausdorff distance to a fixed star leaf's boundary.
This is setwise convergence; no uniform parametrization is asserted. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Metric Set Filter
open scoped Topology

def dualBoundary (U:Set Plane) (R:ℝ) : Set Plane :=
  {z|∃ i j:Site, adjacent i j ∧ scaled R i∈U ∧ scaled R j∉U ∧
    z∈tile R i ∧ z∈tile R j}

theorem dual_boundary_eventually {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c:ℝ×ℝ)
    (kernel:∀i,aboutKernel c (a i) (b i))(R:ℕ→ℝ)(rp:∀n,0<R n)
    (large:Tendsto R atTop atTop){ε:ℝ}(p:0<ε) :
    let U:=nativeAxes ⁻¹' rectUnion a b
    ∀ᶠ n in atTop,
      (∀z∈dualBoundary U (R n),∃w∈frontier U,dist z w<ε) ∧
      (∀z∈frontier U,∃w∈dualBoundary U (R n),dist z w<ε) := by
  let U:=nativeAxes ⁻¹' rectUnion a b
  have op:IsOpen U:=nativeAxes.continuous.isOpen_preimage _ (isOpen_iUnion (fun _=>isOpen_Ioo.prod isOpen_Ioo))
  have inv:Tendsto (fun n=>(R n)⁻¹) atTop (𝓝 0):=tendsto_inv_atTop_zero.comp large
  have one:∀ᶠ n in atTop,(5/3:ℝ)/(R n)<ε:=by
    have H:=inv.const_mul (5/3:ℝ)
    simpa only [div_eq_mul_inv,mul_zero] using H.eventually_lt_const (show (5/3:ℝ)*0<ε by simpa only [mul_zero] using p)
  have two:∀ᶠ n in atTop,(2/3:ℝ)*(R n)⁻¹<ε/2:=by
    simpa only [mul_zero] using (inv.const_mul (2/3:ℝ)).eventually_lt_const
      (show (2/3:ℝ)*0<ε/2 by rw [mul_zero];positivity)
  have read (n:ℕ)(v:Site):scaled (R n) v∈U ↔ axialAt (R n) v∈rectUnion a b:=by
    change nativeAxes (scaled (R n) v)∈rectUnion a b ↔ axialAt (R n) v∈rectUnion a b
    simp only [axes_scaled,axialAt]
  filter_upwards [one,two,uniform_star_frontier a b c kernel R rp large (show 0<ε/2 by positivity)] with n small near visits
  constructor
  · rintro z ⟨i,j,adj,inside,outside,hi,_⟩
    obtain ⟨w,front,g⟩:=exposed_hex_near_frontier (rp n) op adj inside outside hi
    exact ⟨w,front,g.trans_lt small⟩
  · intro z hz
    obtain ⟨i,j,e,inn,out,ld,_⟩:=visits z hz
    obtain ⟨w,wi,wj⟩:=meeting_of_adjacent (rp n) e
    refine ⟨w,⟨i,j,e,(read n i).mpr inn,fun h=>out ((read n j).mp h),wi,wj⟩,?_⟩
    have wnear:dist w (scaled (R n) i)<ε/2:=(dist_to_equilateralVoronoi_center_le (rp n) wi).trans_lt near
    rw [dist_comm z w]
    linarith only [dist_triangle w (scaled (R n) i) z,wnear,ld]

theorem dual_boundary_converges {I:Type*}[Finite I](a b:I→ℝ×ℝ)(c:ℝ×ℝ)
    (kernel:∀i,aboutKernel c (a i) (b i))(R:ℕ→ℝ)(rp:∀n,0<R n)
    (large:Tendsto R atTop atTop) :
    let U:=nativeAxes ⁻¹' rectUnion a b
    Tendsto (fun n=>hausdorffDist (dualBoundary U (R n)) (frontier U)) atTop (𝓝 0) := by
  intro U
  apply Metric.tendsto_nhds.mpr
  intro ε ep
  filter_upwards [dual_boundary_eventually a b c kernel R rp large (show 0<ε/2 by positivity)] with n h
  have bd:=hausdorffDist_le_of_mem_dist (show 0≤ε/2 by positivity)
    (fun z hz=>by obtain ⟨w,hw,sw⟩:=h.1 z hz;exact ⟨w,hw,sw.le⟩)
    (fun z hz=>by obtain ⟨w,hw,sw⟩:=h.2 z hz;exact ⟨w,hw,sw.le⟩)
  rw [Real.dist_eq,sub_zero,abs_of_nonneg hausdorffDist_nonneg]
  linarith only [bd,ep]

#print axioms dual_boundary_converges
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end

