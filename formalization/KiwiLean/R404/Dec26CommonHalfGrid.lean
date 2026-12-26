import KiwiLean.R404.Dec26HalfGridCover
import KiwiLean.R404.Dec26ScaleWeightedProgram
/-! The finite list of charts is *the same list at every magnification*.
This prevents a varying number of inputs or a moving Boolean formula
from being smuggled into a convergence claim. -/
namespace KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
open Set GPSPlane.Cutoff.Moment.Seam
open scoped Classical
noncomputable section

theorem dist_scaled (n:ℕ)(u v:Site):
    latticeDist (magnify n u) (magnify n v)=n*latticeDist u v:=by
  change max (v.1*n-u.1*n).natAbs (v.2*n-u.2*n).natAbs=n*max (v.1-u.1).natAbs (v.2-u.2).natAbs
  rw [←sub_mul,←sub_mul,Int.natAbs_mul,Int.natAbs_mul,Int.natAbs_natCast]
  rw [mul_comm (n:ℕ),max_mul]
theorem half_scaled (n m:ℕ)(j:Site):halfGrid (n*m) j=magnify n (halfGrid m j):=by
  apply Prod.ext
  · change (2*j.1+1)*(↑(n*m):ℤ)=((2*j.1+1)*(m:ℤ))*n
    push_cast;ring
  change (2*j.2+1)*(↑(n*m):ℤ)=((2*j.2+1)*(m:ℤ))*n
  push_cast;ring

theorem belongs_half {K m:ℕ}{x y j:Site}:
    j∈halfIndices K m x y ↔ latticeDist 0 j≤K+1 ∧
        3*(2*m)<latticeDist (halfGrid m j) x ∧ 3*(2*m)<latticeDist (halfGrid m j) y:=by
  change (_ ∧ 3*(2*m)<latticeDist (node (2*m) j) (x-halfShift m) ∧
    3*(2*m)<latticeDist (node (2*m) j) (y-halfShift m))↔_
  have eq (z:Site):latticeDist (halfGrid m j) z=latticeDist (node (2*m) j) (z-halfShift m):=by
    rw [half_eq_shift]
    have t:=latticeDist_add_left (halfShift m) (node (2*m) j) (z-halfShift m)
    rw [show halfShift m+(z-halfShift m)=z by abel] at t
    exact t
  rw [eq,eq]

theorem same_indices (K m:ℕ){n:ℕ}(np:0<n)(x y:Site):
    halfIndices K (n*m) (magnify n x) (magnify n y)=halfIndices K m x y:=by
  ext j
  rw [belongs_half,belongs_half,half_scaled,dist_scaled,dist_scaled,
    show 3*(2*(n*m))=n*(3*(2*m)) by ring]
  exact and_congr_right (fun _=>and_congr (Nat.mul_lt_mul_left np) (Nat.mul_lt_mul_left np))

theorem common_grid_cover {K m n:ℕ}(np:0<n)(mp:0<m){x y z:Site}
    (bound:latticeDist (halfShift (n*m)) z≤K*(2*(n*m)))
    (away:4*(2*(n*m))<latticeDist z (magnify n x) ∧ 4*(2*(n*m))<latticeDist z (magnify n y)):
    ∃j:halfIndices K m x y,z∈boxAround (magnify n (halfCenter K m x y j)) (2*(n*m)):=by
  obtain ⟨j,hit⟩:=half_cover (Nat.mul_pos np mp) bound away
  have membership:j.val∈halfIndices K m x y:=(same_indices K m np x y) ▸ j.property
  refine ⟨⟨j.val,membership⟩,?_⟩
  change z∈boxAround (magnify n (halfGrid m j.val)) (2*(n*m))
  rw [←half_scaled]
  exact hit

#print axioms common_grid_cover
end
end KiwiLean.R404.Triangular.Drive.BankDual.SolidHoles.SquareSeams
