import KiwiLean.R404.RingRoughWallSector

/-! All axial tests entering the amplitude have coherent lattice
levels. This includes all slivers left by erasing translated pixels,
all cropped corners, and all four sides of the conditioning square. -/
noncomputable section
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
open Set MeasureTheory Filter GPSMarks GPSLocal Snapshot Bridge Fill RimRead
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop.Peel
open KiwiLean.R404.GPSRoom GPSRoom.Signals Seam Seam.Arms PivotalAngle.Amplitude Corridor
open scoped Topology Classical

namespace Banks
variable {L : Lines} {r : ℕ → ℕ}

theorem centered_box (lo : Tracks L (fun n => -(r n:ℤ))) (hi : Tracks L (fun n => (r n:ℤ))) :
    AlignedSet L (box (fun _ => 0) r) := by
  simp only [AlignedSet,box,single,Finset.mem_singleton,forall_eq,Rect.box,
    Prod.fst_zero,Prod.snd_zero,zero_add,zero_sub]
  exact ⟨lo,hi,lo,hi⟩

theorem Steps.square (s : Steps L r) : AlignedSet L (box (fun _ => 0) r) :=
  centered_box (s.line (-1) (by intro n; simp)) (s.line 1 (by intro n; simp))

theorem Steps.hole (s : Steps L r) (l : ℕ) :
    AlignedSet L (box (fun _ => 0) (fun n => l*r n-1)) := by
  have zero : Tracks L (fun _ => 0) := s.line 0 (by intro n; simp)
  have lo : Tracks L (fun n => -((l*r n:ℕ):ℤ)) := s.line (-l) (by intro n; simp)
  have hi : Tracks L (fun n => ((l*r n:ℕ):ℤ)) := s.line l (by intro n; simp)
  apply centered_box
  · exact ((lo.add 1).min zero).congr (Eventually.of_forall fun _ => by dsimp;omega)
  exact ((hi.sub 1).max zero).congr (Eventually.of_forall fun _ => by dsimp;omega)

def Coherent (L : Lines) (H : Probe) : Prop :=
  AlignedSet L H.D ∧ AlignedSet L H.P ∧ AlignedSet L H.Q

theorem coherent_portals {z : ℕ → Site} {M : PortalCutoff} {H : Probe} (mem : H ∈ portals z M) :
    ∃ q, Coherent (grid q) H := by
  simp only [portals,mem_iUnion,mem_range] at mem
  obtain ⟨v,u,a,vu,ap,_,C,_,m,_,⟨b,i,j⟩,rfl⟩ := mem
  have lp : 0 < C*m := by have := i.isLt; omega
  let q : ℚ := a/(C*m:ℕ)
  have val : (q:ℝ) = (a:ℝ)/(C*m:ℕ) := by simp [q]
  have qp : 0 < (q:ℝ) := by rw [val]; positivity
  have line : Steps (grid q) (fun n => Rim.roadWidth a C m (meshRadius n)) := by
    refine grid_steps qp fun n => ?_
    rw [Rim.roadWidth,val,div_mul_eq_mul_div]
  have F := grid_pixels q (F:=Rim.portalGrid v u vu) (Rim.flat_disk vu).choose_spec.1
  refine ⟨q,F.remove (line.hole _),line.sector i,?_⟩
  cases j with
  | none => exact F.edge
  | some t => exact line.row t

theorem coherent_panels {H : Probe} (mem : H ∈ panels) :
    ∃ q, Coherent (grid q) H := by
  simp only [panels,mem_iUnion,mem_range] at mem
  obtain ⟨k,i,_,T,j,rfl⟩ := mem
  let q : ℚ := ((i:ℚ)+1)⁻¹
  have val : (q:ℝ) = panelStep i := by simp [q,panelStep]
  have line : Steps (grid q) (fun n => ⌊panelStep i*meshRadius n⌋₊) :=
    grid_steps (val.symm ▸ panel_step_pos i) (fun n => by rw [val])
  have colors_ok (d : Fin 3) : AlignedSet (grid q) (colors T d) := by
    intro t ht
    obtain ⟨p,_,rfl⟩ := Finset.mem_image.mp ht
    exact grid_pixel q (atlas_exists k).choose_spec.1 p.property
  refine ⟨q,(colors_ok 0).remove line.square,?_⟩
  rcases j with _|(_|_)
  · exact ⟨colors_ok 1,colors_ok 2⟩
  · exact ⟨colors_ok 1,line.square.near⟩
  exact ⟨colors_ok 2,line.square.near⟩

#print axioms coherent_portals
#print axioms coherent_panels
end Banks
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment
