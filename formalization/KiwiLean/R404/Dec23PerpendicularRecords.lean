import KiwiLean.R398.PerpendicularCrossing
import KiwiLean.R404.TriangularRectangleWalkTrim

/-! The stripped-down discrete crosscut proof already meets the exact rectangle
interface required by the shield records. No conformal/Cardy analytic modules
are needed for this purely deterministic planar intersection. -/
namespace KiwiLean.R404.Triangular
open Set

theorem recordRectangleCrossingsIntersect : LatticeRectangleCrossingsIntersect := by
  intro a b c d U V z₀ z₁ w₀ w₁ ab cd l r bot top p q
  let W := (b-a).toNat
  let H := (d-c).toNat
  have Wn : (W:ℤ)=b-a := Int.toNat_of_nonneg (by omega)
  have Hn : (H:ℤ)=d-c := Int.toNat_of_nonneg (by omega)
  have Wp : 0<W := by omega
  have bw : a+(W:ℤ)=b := by omega
  have dh : c+(H:ℤ)=d := by omega
  have ins : latticeAxisRectangle a b c d ⊆ axisRectangle a c W H := by
    rintro z ⟨lx,rx,ly,ry⟩
    exact ⟨⟨lx,bw.symm ▸ rx⟩,⟨ly,dh.symm ▸ ry⟩⟩
  exact perpendicular_walks_meet Wp (inter_subset_right.trans ins) (inter_subset_right.trans ins)
    l (r.trans bw.symm) bot (top.trans dh.symm) p q

#print axioms recordRectangleCrossingsIntersect
end KiwiLean.R404.Triangular
