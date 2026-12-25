import KiwiLean.R404.Dec25CorridorSlitRectangles
import Mathlib.Data.Int.DivMod

/-! Whole microscopic cutoff cells are actual integer rectangles, not
disks or approximate continuum rectangles. Negative labels and the
nontrivial last included lattice layer use Euclidean division. -/
namespace KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam
open Set

def coarseRect (r:ℕ)(v:Site):Rect :=
  let k:ℤ:=r+1
  ⟨v.1*k,(v.1+1)*k-1,v.2*k,(v.2+1)*k-1⟩

theorem ediv_cell {k:ℤ}(pos:0<k)(z j:ℤ):z/k=j ↔ j*k≤z ∧ z≤(j+1)*k-1 := by
  have left: j≤z/k ↔ j*k≤z:= Int.le_ediv_iff_mul_le pos
  have right:z/k<j+1 ↔ z<(j+1)*k:= Int.ediv_lt_iff_lt_mul pos
  omega

theorem coarseRect_exact (r:ℕ)(z v:Site):
    (z.1/((r:ℤ)+1),z.2/((r:ℤ)+1))=v ↔ z∈(coarseRect r v).sites := by
  have p:0<(r:ℤ)+1:=by omega
  rw [Prod.ext_iff]
  change (_=v.1 ∧ _=v.2) ↔ _≤z.1 ∧ z.1≤_ ∧ _≤z.2 ∧ z.2≤_
  rw [ediv_cell p,ediv_cell p]
  tauto

theorem removed_cells (r:ℕ)(A:Finset Site) :
    {z:Site|(z.1/((r:ℤ)+1),z.2/((r:ℤ)+1))∈A} = ⋃j∈A,(coarseRect r j).sites := by
  ext z
  simp only [mem_ofPred_eq,mem_iUnion,exists_prop,←coarseRect_exact]
  constructor
  · intro h
    exact ⟨_,h,rfl⟩
  · rintro ⟨j,h,e⟩
    exact e.symm ▸ h

#print axioms coarseRect_exact
#print axioms removed_cells
end KiwiLean.R404.Triangular.GPSPlane.Cutoff.Moment.Seam

