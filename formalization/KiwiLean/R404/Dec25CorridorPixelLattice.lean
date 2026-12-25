import KiwiLean.R404.Dec25CorridorPixelCover
import KiwiLean.R404.Dec25CorridorPhysicalAxes
import KiwiLean.R404.Dec25CorridorRailGeometry

/-! Raster ports of robust chart guards are genuine finite Boolean
combinations of integral axial cut levels. Open-side conventions are
exact even when an endpoint itself hits an integral lattice line. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set GPSRoom Metric
open scoped Classical

def pixelRect (R:ℝ)(j:Pixel):Rect :=
  ⟨⌊(j.1.1-j.2)*R⌋+1,⌈(j.1.1+j.2)*R⌉-1,⌊(j.1.2-j.2)*R⌋+1,⌈(j.1.2+j.2)*R⌉-1⟩

private theorem int_at_open {R a b:ℝ}(rp:0<R)(i:ℤ) :
    (a < (i:ℝ)/R ∧ (i:ℝ)/R < b) ↔ (⌊a*R⌋ + 1 ≤ i ∧ i ≤ ⌈b*R⌉ - 1) := by
  rw [lt_div_iff₀ rp,div_lt_iff₀ rp,←Int.floor_lt,←Int.lt_ceil]
  omega

theorem pixelRect_exact {R:ℝ}(rp:0<R)(j:Pixel)(z:Site) :
    nativeAxes (scaled R z)∈ball j.1 j.2 ↔ z∈(pixelRect R j).sites := by
  rw [axes_scaled,mem_pixel]
  have x:=int_at_open (a:=j.1.1-j.2) (b:=j.1.1+j.2) rp z.1
  have y:=int_at_open (a:=j.1.2-j.2) (b:=j.1.2+j.2) rp z.2
  change j.1.1-j.2 < (z.1:ℝ)/R ∧ (z.1:ℝ)/R < j.1.1+j.2 ∧
    j.1.2-j.2 < (z.2:ℝ)/R ∧ (z.2:ℝ)/R < j.1.2+j.2 ↔ ⌊(j.1.1-j.2)*R⌋+1≤z.1 ∧ z.1≤⌈(j.1.1+j.2)*R⌉-1 ∧
    ⌊(j.1.2-j.2)*R⌋+1≤z.2 ∧ z.2≤⌈(j.1.2+j.2)*R⌉-1
  tauto

theorem raster_fixed {R:ℝ}(rp:0<R)(F:Finset Pixel)(X Y:Finset ℤ)
    (bound:∀j∈F, (pixelRect R j).xlo-1∈X ∧ (pixelRect R j).xhi∈X ∧
      (pixelRect R j).ylo-1∈Y ∧ (pixelRect R j).yhi∈Y) :
    FixedBy X Y (scaled R ⁻¹' pixelUnion nativeAxes F) := by
  intro u v ex ey
  change (scaled R u∈pixelUnion nativeAxes F ↔ scaled R v∈pixelUnion nativeAxes F)
  simp only [pixelUnion,Set.mem_iUnion,Set.mem_preimage,exists_prop]
  apply exists_congr
  intro j
  apply and_congr_right
  intro hj
  obtain ⟨xl,xh,yl,yh⟩:=bound j hj
  exact (pixelRect_exact rp j _).trans (((rectangle_fixed _ xl xh yl yh) u v ex ey).trans (pixelRect_exact rp j _).symm)

#print axioms pixelRect_exact
#print axioms raster_fixed
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
end
