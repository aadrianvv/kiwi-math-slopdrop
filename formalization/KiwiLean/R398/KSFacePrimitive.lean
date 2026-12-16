import KiwiLean.R404.TriangularPaths
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic

/-! # Exact integration of a closed form on the full triangular lattice
Signed finite row/column sums produce a primitive in any additive abelian group.
Applied over ZMod 2, this recovers site colors from honeycomb interfaces
without invoking a topological cycle-decomposition theorem. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel.KS

open Set Relation Finset KiwiLean.R404.Triangular
open scoped BigOperators
noncomputable section

variable {G : Type*} [AddCommGroup G]

def signedPrefix (f : ℤ → G) (z : ℤ) : G :=
  if 0 ≤ z then ∑ k ∈ Finset.Ico 0 z, f k else -∑ k ∈ Finset.Ico z 0, f k

theorem signedPrefix_zero (f : ℤ → G) : signedPrefix f 0 = 0 := by
  simp [signedPrefix]

theorem signedPrefix_add_one (f : ℤ → G) (z : ℤ) :
    signedPrefix f (z+1) = signedPrefix f z + f z := by
  unfold signedPrefix
  by_cases hn : 0 ≤ z
  · have split : Finset.Ico 0 (z+1) = insert z (Finset.Ico 0 z) := by
      ext k
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    rw [ite_eq_left hn,ite_eq_left (show 0 ≤ z+1 by omega),split,Finset.sum_insert (by simp)]
    abel
  · have split : Finset.Ico z 0 = insert z (Finset.Ico (z+1) 0) := by
      ext k
      simp only [Finset.mem_Ico,Finset.mem_insert]
      omega
    rw [ite_eq_right hn,split,Finset.sum_insert (by simp)]
    by_cases hz : 0 ≤ z+1
    · have eq : z+1=0 := by omega
      simp only [eq, ite_eq_left (le_refl (0:ℤ)), Finset.Ico_self, Finset.sum_empty]
      abel
    · rw [ite_eq_right hz]
      abel

def gridPotential (H W : ℤ → ℤ → G) (i j : ℤ) : G :=
  signedPrefix (fun k => H k 0) i + signedPrefix (W i) j

def closedTriangles (H W D : ℤ → ℤ → G) : Prop :=
  ∀ i j, H i j + D i j = W i j ∧ D i j + H i (j+1) = W (i+1) j

theorem gridPotential_vertical (H W : ℤ → ℤ → G) (i j : ℤ) :
    gridPotential H W i (j+1) - gridPotential H W i j = W i j := by
  unfold gridPotential
  rw [signedPrefix_add_one]
  abel

theorem gridPotential_horizontal {H W D : ℤ → ℤ → G} (hc : closedTriangles H W D) (i j : ℤ) :
    gridPotential H W (i+1) j-gridPotential H W i j = H i j := by
  have move (t : ℤ) : (gridPotential H W (i+1) (t+1)-gridPotential H W i (t+1)-H i (t+1)) =
      (gridPotential H W (i+1) t-gridPotential H W i t-H i t) := by
    have l := sub_eq_iff_eq_add.mp (gridPotential_vertical H W (i+1) t)
    have r := sub_eq_iff_eq_add.mp (gridPotential_vertical H W i t)
    rcases hc i t with ⟨hl,hr⟩
    rw [l,r,← hl,← hr]
    abel
  have zero : gridPotential H W (i+1) 0-gridPotential H W i 0 = H i 0 := by
    simp only [gridPotential,signedPrefix_zero,add_zero,signedPrefix_add_one]
    abel
  have all : ∀ t : ℤ, gridPotential H W (i+1) t-gridPotential H W i t-H i t = 0 := by
    intro t
    induction t using Int.induction_on with
    | zero => rw [zero,sub_self]
    | succ n ih => exact (move n).trans ih
    | pred n ih =>
      have eq := move (-(n:ℤ)-1)
      rw [sub_add_cancel] at eq
      simpa only [Int.negSucc_eq, Nat.cast_succ, neg_add_rev, sub_eq_add_neg, add_comm] using eq.symm.trans ih
  exact sub_eq_zero.mp (all j)

theorem gridPotential_diagonal {H W D : ℤ → ℤ → G} (hc : closedTriangles H W D)
    (i j : ℤ) :
    gridPotential H W i (j+1)-gridPotential H W (i+1) j = D i j := by
  have l := sub_eq_iff_eq_add.mp (gridPotential_vertical H W i j)
  have r := sub_eq_iff_eq_add.mp (gridPotential_horizontal hc i j)
  rw [l,r,← (hc i j).1]
  abel

theorem adjacent_coordinate_cases {x y : Site} (h : adjacent x y) :
    y=(x.1+1,x.2) ∨ x=(y.1+1,y.2) ∨ y=(x.1,x.2+1) ∨ x=(y.1,y.2+1) ∨
      ∃ i j : ℤ, (x=(i+1,j) ∧ y=(i,j+1)) ∨ (y=(i+1,j) ∧ x=(i,j+1)) := by
  rcases x with ⟨i,j⟩
  rcases y with ⟨k,l⟩
  simp only [adjacent,abs_eq (by norm_num : (0:ℤ) ≤ 1)] at h
  simp only [Prod.mk.injEq]
  rcases h with ⟨e,s⟩|⟨s,e⟩|⟨s,e⟩
  · omega
  · omega
  · right;right;right;right
    rcases e with e|e
    · refine ⟨i,l,Or.inr ⟨⟨?_,rfl⟩,⟨rfl,?_⟩⟩⟩ <;> omega
    · refine ⟨k,j,Or.inl ⟨⟨?_,rfl⟩,⟨rfl,?_⟩⟩⟩ <;> omega

/-- A potential whose increments vanish along a walk is constant along it. -/
theorem eq_of_walk {U : Set Site} {u v : Site} {P : Site → G} (w : Walk U u v)
    (h : ∀ p ∈ U, ∀ q ∈ U, adjacent p q → P q-P p = 0) : P v=P u := by
  obtain ⟨start,walk⟩ := w
  induction walk with
  | refl => rfl
  | @tail x y prev edge ih =>
    have xm := (show Walk U u x from ⟨start,prev⟩).target_mem
    exact (sub_eq_zero.mp (h x xm y edge.2 edge.1)).trans ih

#print axioms gridPotential_horizontal
#print axioms gridPotential_diagonal
#print axioms adjacent_coordinate_cases

end
end KiwiLean.R398.Arm.Transform.Stop.Peel.KS
