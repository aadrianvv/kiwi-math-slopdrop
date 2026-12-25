import KiwiLean.R404.Dec25CorridorRasterGuard
import KiwiLean.R404.Dec25CorridorPixelLattice

/-! A single simultaneous ordinary rectilinear test lies between a
harder and an easier full set of chart tests. It holds for arbitrary
mesh-dependent recolorings, so no convergence is assumed for their laws. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane
open Set Filter GPSRoom GPSQuad RimRead
open scoped Topology Classical

structure PixelTest where
  domain : Finset Pixel
  left : Finset Pixel
  right : Finset Pixel

def PixelTest.read (q:PixelTest)(R:ℝ)(w:Config):Prop :=
  across (openSites w ∩ pixelSites q.domain R) (pixelSites q.left R) (pixelSites q.right R)

theorem simultaneous_raster {I:Type*} [Fintype I] (hard easy:I→Quad Plane)
    (sep:∀i,Robust (easy i) (hard i)) (R:ℕ→ℝ)(rp:∀n,0<R n)(large:Tendsto R atTop atTop) :
    ∃ T:I→PixelTest,∀ᶠ n in atTop,∀w:Config,
      ((∀i,crossed (region (R n) w) (hard i)) → ∀i,(T i).read (R n) w) ∧
      ((∀i,(T i).read (R n) w) → ∀i,crossed (region (R n) w) (easy i)) := by
  choose D L H κ kp ok using fun i=>raster_guard (sep i)
  refine ⟨fun i=>⟨D i,L i,H i⟩,?_⟩
  have inv:Tendsto (fun n=>(4/3:ℝ)/R n) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,div_eq_mul_inv,mul_zero] using (tendsto_inv_atTop_zero.comp large).const_mul (4/3:ℝ)
  filter_upwards [Filter.eventually_all.mpr (fun i=>inv.eventually_lt_const (kp i))] with n small w
  exact ⟨fun all i=>(ok i (rp n) (small i) w).1 (all i),
         fun all i=>(ok i (rp n) (small i) w).2 (all i)⟩

#print axioms simultaneous_raster
end KiwiLean.R404.Triangular.GPSPlane
end

