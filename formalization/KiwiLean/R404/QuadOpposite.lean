import KiwiLean.R404.QuadJunction

/-! Read the exact sites on each shore, including the
single diagonal extra site at the lower or upper end. -/
namespace KiwiLean.R404.Triangular.QuadLimit
open KiwiLean.R398.Arm KiwiLean.R398.Arm.Transform.Stop
open Peel Peel.KS.Hex Peel.SC Cardy Boundary
open Set MeasureTheory Filter Metric Real
open scoped Topology Classical
noncomputable section

namespace Square
def shore (w : Bool) (n : ℕ) (l h : ℤ) := {x : Site |
    x.1 = innerX w n ∧ l-1+rise w ≤ x.2 ∧ x.2 ≤ h+rise w}

theorem apart (n : ℕ) (l h u v : ℤ) :
    Disjoint (unionTiles (column true n l h)) (unionTiles (column false n u v)) := by
  apply disjoint_left.mpr
  intro z a b
  obtain ⟨x,hx,p⟩ := mem_union.mp a
  obtain ⟨y,hy,q⟩ := mem_union.mp b
  have t := touching p q
  have i : x.1 = -(n:ℤ)-1 := hx.1
  have j : y.1 = (n:ℤ)+1 := hy.1
  simp only [Prod.ext_iff,adjacent,abs_eq (by norm_num : (0:ℤ) ≤ 1)] at t
  omega

variable {w : Bool} {n : ℕ} {l h : ℤ} {x : Site}

theorem Run.read (a : Run w n l h) (m : x ∈ sites n) :
    (∃ y, Exposed (sites n) x y ∧ y ∈ column w n l h) ↔ x ∈ shore w n l h := by
  constructor
  · rintro ⟨y,e,hy⟩
    have ed := e.adj
    cases w <;> simp only [column,shore,member,adjacent,abs_le,abs_eq (by norm_num : (0:ℤ) ≤ 1),
      Set.mem_ofPred_eq,innerX,outerX,rise,Bool.false_eq_true,ite_true,ite_false] at ed hy m ⊢ <;> omega
  intro z
  have go (k : ℤ) (lo : l ≤ k) (hi : k ≤ h) (adj : adjacent x (outerX w n,k)) :
      ∃ y, Exposed (sites n) x y ∧ y ∈ column w n l h := by
    have hit : (outerX w n,k) ∈ column w n l h := ⟨rfl,lo,hi⟩
    exact ⟨_,⟨m,outside _ _ _ _ hit,adj⟩,hit⟩
  have ord := a.whole
  cases w <;> simp only [shore,Set.mem_ofPred_eq,innerX,rise,Bool.false_eq_true,
    ite_true,ite_false] at z
  · by_cases hi : x.2 ≤ h
    · exact go x.2 (by omega) hi (Or.inl ⟨by rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)];simp only [outerX,Bool.false_eq_true,ite_false];omega,rfl⟩)
    exact go h ord le_rfl (Or.inr (Or.inr ⟨by change (n:ℤ)+1+h = _;omega,by rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)];simp only [outerX,Bool.false_eq_true,ite_false];omega⟩))
  by_cases lo : l ≤ x.2
  · exact go x.2 lo (by omega) (Or.inl ⟨by rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)];simp only [outerX,ite_true];omega,rfl⟩)
  exact go l le_rfl ord (Or.inr (Or.inr ⟨by change -(n:ℤ)-1+l = _;omega,by rw [abs_eq (by norm_num : (0:ℤ) ≤ 1)];simp only [outerX,ite_true];omega⟩))

#print axioms Run.read
end Square

end
end KiwiLean.R404.Triangular.QuadLimit
