import KiwiLean.R398.CardyGridIntegral
import KiwiLean.R398.PeelTileChart

/-! Double the lattice and add each nearest neighbor. The
resulting thickening projects back to the original graph. On the
exterior, edge midpoints still see exactly their two endpoints. -/
noncomputable section
namespace KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
open KiwiLean.R404.Triangular Set Filter Metric SC.Grid
open scoped Topology Classical

namespace Double
variable {x y z p q : Site}

def Near (x y : Site) : Prop := x = y ∨ adjacent x y

theorem near_iff : Near x y ↔
    |x.1-y.1| ≤ 1 ∧ |x.2-y.2| ≤ 1 ∧ |x.1+x.2-(y.1+y.2)| ≤ 1 := by
  simp only [Near,Prod.ext_iff,adjacent,abs_eq (by norm_num : (0:ℤ) ≤ 1),abs_le]
  omega

theorem Near.symm (e : Near x y) : Near y x :=
  e.imp Eq.symm adjacent_symm

theorem Near.walk {U : Set Site} (e : Near x y) (a : x ∈ U) (b : y ∈ U) :
    Walk U x y := by
  rcases e with rfl|e
  · exact .refl a
  exact (Walk.refl a).tail e b

theorem project (a : Near (x+x) p) (b : Near (y+y) q) (e : Near p q) :
    Near x y := by
  simp only [near_iff,abs_le,Prod.fst_add,Prod.snd_add] at *
  omega

theorem nodes (e : Near (x+x) (y+y)) : x = y := by
  simp only [near_iff,abs_le,Prod.fst_add,Prod.snd_add] at e
  rw [Prod.ext_iff]
  omega

theorem half (e : Near x y) : Near (x+x) (x+y) := by
  simp only [near_iff,abs_le,Prod.fst_add,Prod.snd_add] at *
  omega

theorem midpoint (e : Near x y) (a : Near (z+z) (x+y)) : z = x ∨ z = y := by
  simp only [near_iff,abs_le,Prod.fst_add,Prod.snd_add,Prod.ext_iff] at *
  omega

theorem net (p : Site) : ∃ x : Site, Near (x+x) p := by
  by_cases h : p.1 % 2 = 1 ∧ p.2 % 2 = 1
  · refine ⟨(p.1/2+1,p.2/2),?_⟩
    simp only [near_iff,abs_le,Prod.fst_add,Prod.snd_add]
    omega
  refine ⟨(p.1/2,p.2/2),?_⟩
  simp only [near_iff,abs_le,Prod.fst_add,Prod.snd_add]
  omega

end Double

end KiwiLean.R398.Arm.Transform.Stop.Peel.TileDomain
