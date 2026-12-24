import KiwiLean.R404.TriangularPaths
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic

/-! A closed complex edge form on the triangular lattice has
a local primitive on every axis-aligned rectangular grid.
Horizontal, vertical, and true triangular diagonal increments
are all recovered. This avoids global cycle homology when
corrected local derivatives are patched on overlaps. -/

namespace KiwiLean.R398.Arm.Transform.Stop.Peel

open KiwiLean.R404.Triangular Set Relation
open scoped BigOperators
noncomputable section

def corner (a : Site) (i j : ℕ) : Site := (a.1+(i:ℤ),a.2+(j:ℤ))

def localGrid (a : Site) (m n : ℕ) : Set Site :=
  {u | ∃ i ≤ m, ∃ j ≤ n, u = corner a i j}

def hor (A : Site → Site → ℂ) (a : Site) (i j : ℕ) :=
  A (corner a i j) (corner a (i+1) j)

def vert (A : Site → Site → ℂ) (a : Site) (i j : ℕ) :=
  A (corner a i j) (corner a i (j+1))

def diag (A : Site → Site → ℂ) (a : Site) (i j : ℕ) :=
  A (corner a (i+1) j) (corner a i (j+1))

/-- The two genuine elementary triangles in each square are closed,
with their respective orientations given by the three increments. -/
def closedFaces (A : Site → Site → ℂ) (a : Site) (m n : ℕ) : Prop :=
  ∀ i < m, ∀ j < n,
    hor A a i j + diag A a i j = vert A a i j ∧
    diag A a i j + hor A a i (j+1) = vert A a (i+1) j

def rectangularPrimitive (A : Site → Site → ℂ) (a : Site) (i j : ℕ) : ℂ :=
  (∑ k ∈ Finset.range i, hor A a k 0) + (∑ k ∈ Finset.range j, vert A a i k)

theorem primitive_vert (A : Site → Site → ℂ) (a : Site) (i j : ℕ) :
    rectangularPrimitive A a i (j+1)-rectangularPrimitive A a i j = vert A a i j := by
  simp only [rectangularPrimitive,Finset.sum_range_succ]
  ring

theorem primitive_hor {A : Site → Site → ℂ} {a : Site} {m n : ℕ} (faces : closedFaces A a m n)
    {i j : ℕ} (hi : i < m) (hj : j ≤ n) :
    rectangularPrimitive A a (i+1) j - rectangularPrimitive A a i j = hor A a i j := by
  induction j with
  | zero =>
    simp only [rectangularPrimitive,Finset.sum_range_zero,add_zero,Finset.sum_range_succ]
    ring
  | succ j ih =>
    have prev := ih (by omega)
    have h₁ := primitive_vert A a i j
    have h₂ := primitive_vert A a (i+1) j
    obtain ⟨f₁,f₂⟩ := faces i hi j (by omega)
    linear_combination prev - h₁ + h₂ + f₁ - f₂

theorem primitive_diag {A : Site → Site → ℂ} {a : Site} {m n : ℕ} (faces : closedFaces A a m n)
    {i j : ℕ} (hi : i < m) (hj : j < n) :
    rectangularPrimitive A a i (j+1) - rectangularPrimitive A a (i+1) j = diag A a i j := by
  have v := primitive_vert A a i j
  have h := primitive_hor faces hi hj.le
  linear_combination v - h - (faces i hi j hj).1

def sitePrimitive (A : Site → Site → ℂ) (a u : Site) : ℂ :=
  rectangularPrimitive A a (u.1-a.1).toNat (u.2-a.2).toNat

theorem sitePrimitive_corner (A : Site → Site → ℂ) (a : Site) (i j : ℕ) :
    sitePrimitive A a (corner a i j) = rectangularPrimitive A a i j := by
  unfold sitePrimitive corner
  simp only
  rw [add_sub_cancel_left,add_sub_cancel_left,Int.toNat_natCast,Int.toNat_natCast]

private def forwardRel (i j k l : ℕ) : Prop :=
  (k=i+1 ∧ l=j) ∨ (k=i ∧ l=j+1) ∨ (i=k+1 ∧ l=j+1)

private theorem adjacent_indices {a : Site} {i j k l : ℕ}
    (h : adjacent (corner a i j) (corner a k l)) :
    forwardRel i j k l ∨ forwardRel k l i j := by
  change (|(a.1+(k:ℤ))-(a.1+(i:ℤ))|=1 ∧ a.2+(l:ℤ)=a.2+(j:ℤ)) ∨
    (a.1+(k:ℤ)=a.1+(i:ℤ) ∧ |(a.2+(l:ℤ))-(a.2+(j:ℤ))|=1) ∨
    ((a.1+(k:ℤ))+(a.2+(l:ℤ))=(a.1+(i:ℤ))+(a.2+(j:ℤ)) ∧ |(a.1+(k:ℤ))-(a.1+(i:ℤ))|=1) at h
  unfold forwardRel
  rcases h with ⟨e,s⟩|⟨s,e⟩|⟨s,e⟩
  · rcases abs_choice ((a.1+(k:ℤ))-(a.1+(i:ℤ))) with h|h <;> rw [h] at e <;> omega
  · rcases abs_choice ((a.2+(l:ℤ))-(a.2+(j:ℤ))) with h|h <;> rw [h] at e <;> omega
  · rcases abs_choice ((a.1+(k:ℤ))-(a.1+(i:ℤ))) with h|h <;> rw [h] at e <;> omega

private theorem primitive_forward {A : Site → Site → ℂ} {a : Site} {m n : ℕ}
    (faces : closedFaces A a m n) {i j k l : ℕ}
    (hi : i ≤ m) (hj : j ≤ n) (hk : k ≤ m) (hl : l ≤ n) (rel : forwardRel i j k l) :
    rectangularPrimitive A a k l-rectangularPrimitive A a i j = A (corner a i j) (corner a k l) := by
  rcases rel with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact primitive_hor faces (by omega) hj
  · exact primitive_vert _ _ _ _
  · exact primitive_diag faces (by omega) (by omega)

theorem sitePrimitive_edge {A : Site → Site → ℂ} {a : Site} {m n : ℕ}
    (faces : closedFaces A a m n) (skew : ∀ {u v}, adjacent u v → A v u = -A u v)
    {u v : Site} (hu : u ∈ localGrid a m n) (hv : v ∈ localGrid a m n) (edge : adjacent u v) :
    sitePrimitive A a v-sitePrimitive A a u = A u v := by
  obtain ⟨i,hi,j,hj,rfl⟩ := hu
  obtain ⟨k,hk,l,hl,rfl⟩ := hv
  rw [sitePrimitive_corner,sitePrimitive_corner]
  rcases adjacent_indices edge with h|h
  · exact primitive_forward faces hi hj hk hl h
  · have eq := primitive_forward faces hk hl hi hj h
    rw [skew edge] at eq
    linear_combination -eq

theorem primitive_overlap_difference {A : Site → Site → ℂ} {P Q : Site → ℂ}
    {U : Set Site} {u v : Site} (path : Walk U u v)
    (p : ∀ x ∈ U, ∀ y ∈ U, adjacent x y → P y-P x = A x y)
    (q : ∀ x ∈ U, ∀ y ∈ U, adjacent x y → Q y-Q x = A x y) :
    P v-Q v = P u-Q u := by
  obtain ⟨start,walk⟩ := path
  induction walk with
  | refl => rfl
  | @tail a b prev edge ih =>
    have ha := (show Walk U u a from ⟨start,prev⟩).target_mem
    have hp := p a ha b edge.2 edge.1
    have hq := q a ha b edge.2 edge.1
    linear_combination ih+hp-hq

#print axioms sitePrimitive_edge
#print axioms primitive_overlap_difference

end
end KiwiLean.R398.Arm.Transform.Stop.Peel

