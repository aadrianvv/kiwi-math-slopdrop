import KiwiLean.R404.Dec23EqualDiskCells
import KiwiLean.R404.Dec23ShortRootCutoff
import KiwiLean.R404.Dec23CleanRootPair
/-! A scale-fixed macroscopic span guard is a finite OR of the *same*
ordinary two-terminal disk events. Its lower boundary traps every occupied
site on the actual axial rim, and all its disks are far from every root cell. -/
noncomputable section
namespace KiwiLean.R404.Triangular.RecordCross
open Set Filter Real Metric MeasureTheory KiwiLean.R398.Arm Pivotal
open scoped ENNReal symmDiff Classical
variable {ι:Type*}

def finiteTerminalUnion (J:Finset ι)(Q:ι→Set Site):Set Site:={y|∃j∈J,y∈Q j}

theorem union_terminal_pair (U A:Set Site) (J:Finset ι)(Q:ι→Set Site):
    terminalPair U A (finiteTerminalUnion J Q) ↔ ∃j∈J,terminalPair U A (Q j):=by
  constructor
  · rintro ⟨x,xa,y,⟨j,hj,yj⟩,path⟩
    exact ⟨j,hj,x,xa,y,yj,path⟩
  · rintro ⟨j,hj,x,xa,y,yj,path⟩
    exact ⟨x,xa,y,⟨j,hj,yj⟩,path⟩

/-- Entirely deterministic fixed macroscopic labels; the observation separates
from the core spatially, not by an unknown random limiting aperture. -/
def remoteDiskLabels (o:PhysicalPlane)(b:ℝ)(c:ι→PhysicalPlane)(J:Finset ι):Finset ι:=
  J.filter (fun i=>b≤dist (c i) o)

private theorem dist_bounds {R:ℝ}(p:0<R)(x y:Site):
    (latticeDist x y:ℝ)≤2*(R*dist (scaledEquilateral R x) (scaledEquilateral R y)) ∧
    R*dist (scaledEquilateral R x) (scaledEquilateral R y)≤2*(latticeDist x y:ℝ):=by
  rw [dist_comm,dist_scaledEquilateral_eq p,←mul_div_assoc,mul_comm R,mul_div_cancel_right₀ _ p.ne']
  exact ⟨latticeRadius_le_twice_euclidean (y-x),euclideanRadius_le_two_siteRadius (y-x)⟩

theorem finite_remote_disks_cover_rim {R e b:ℝ}(rp:0<R)(o:Site)(N:ℕ)
    (wide:2*R*(b+e)≤N)(idx:Site→ι)(c:ι→PhysicalPlane)(J:Finset ι)
    (seen:∀y∈occupiedRim (boxAround o N),idx y∈J ∧ y∈locatedDisk R (c (idx y)) e):
    occupiedRim (boxAround o N)⊆
      finiteTerminalUnion (remoteDiskLabels (scaledEquilateral R o) b c J) (fun i=>locatedDisk R (c i) e):=by
  intro y yy
  obtain ⟨jJ,near⟩:=seen y yy
  obtain ⟨inside,y',step,out⟩:=yy
  have H:=latticeDist_triangle o y y'
  have one:=adjacent_latticeDist_le_one step
  change latticeDist o y≤N at inside
  change ¬latticeDist o y'≤N at out
  have distN:latticeDist o y=N:=by omega
  have low: b+e≤dist (scaledEquilateral R y) (scaledEquilateral R o):=by
    have H:=(dist_bounds rp o y).1
    rw [distN,dist_comm] at H
    by_contra! h
    have G:=mul_lt_mul_of_pos_left h (show 0<2*R by positivity)
    linarith only [H,G,wide]
  have T:=dist_triangle (scaledEquilateral R y) (c (idx y)) (scaledEquilateral R o)
  refine ⟨idx y,Finset.mem_filter.mpr ⟨jJ,?_⟩,near⟩
  linarith only [T,low,(show dist (scaledEquilateral R y) (c (idx y))≤e from near)]

theorem remote_cells_are_separated (o:PhysicalPlane){b u e γ R:ℝ}(rp:0<R)(room:u+3*e+2*γ≤b)
    (c:ι→PhysicalPlane)(J:Finset ι){i:ι}{z:Site}(central:dist (scaledEquilateral R z) o≤u)
    (own:z∈locatedDisk R (c i) e):
    ∀a∈locatedDisk R (c i) e,∀y∈finiteTerminalUnion (remoteDiskLabels o b c J) (fun j=>locatedDisk R (c j) e),
      2*(γ*R)≤dist (equilateral a) (equilateral y):=by
  rintro a qa y ⟨j,hj,qy⟩
  have sep:b≤dist (c j) o:=(Finset.mem_filter.mp hj).2
  have root:=dist_triangle (c i) (scaledEquilateral R z) o
  rw [dist_comm (c i) (scaledEquilateral R z)] at root
  have centers:=dist_triangle (c j) (c i) o
  rw [dist_comm (c j) (c i)] at centers
  have C:2*γ+2*e≤dist (c i) (c j):=by
    linarith only [room,central,(show dist (scaledEquilateral R z) (c i)≤e from own),root,centers,sep]
  exact (disk_pair_far_or_short rp qa qy).1 C

/-- Missing the union forces the *entire* component in the full plane
to stay within the short-pair collar. -/
theorem missed_disk_union_is_short {R e b:ℝ}(rp:0<R)(o:Site)(N:ℕ)
    (wide:2*R*(b+e)≤N)(idx:Site→ι)(c:ι→PhysicalPlane)(J:Finset ι)
    (seen:∀y∈occupiedRim (boxAround o N),idx y∈J ∧ y∈locatedDisk R (c (idx y)) e)
    {U:Set Site}{z:Site}{d:ℕ}(root:latticeDist o z≤d)(fits:d≤N)
    (miss:¬hitsPiece U z (finiteTerminalUnion (remoteDiskLabels (scaledEquilateral R o) b c J) (fun i=>locatedDisk R (c i) e))):
    ∀y∈sitePiece U z,latticeDist z y≤d+N:=
  missed_rim_has_short_piece root fits (finite_remote_disks_cover_rim rp o N wide idx c J seen) miss

#print axioms finite_remote_disks_cover_rim
#print axioms remote_cells_are_separated
#print axioms missed_disk_union_is_short
end KiwiLean.R404.Triangular.RecordCross
end
