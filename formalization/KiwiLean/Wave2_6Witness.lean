module

public import Mathlib.Analysis.Convex.Hull
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Basic.Real.Basic
public import Mathlib.Algebra.BigOperators.Fin
import Mathlib.LinearAlgebra.Pi
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The three-dimensional lattice polytope of Wave 2.6. -/

@[expose] public section
namespace KiwiLean.Wave2_6

open Finset

abbrev ZPoint3 := Fin 3 → ℤ
abbrev Point3 := Fin 3 → ℝ

/-- The published generators, indexed in their listed order. -/
def vertex3 : Fin 18 → ZPoint3 :=
  ![![-1,-1,1], ![-1,0,0], ![-1,0,1], ![-1,1,0],
    ![0,-1,0], ![0,-1,1], ![0,0,-1], ![0,1,-1], ![0,1,1], ![0,2,0],
    ![1,-1,0], ![1,0,-1], ![1,0,1], ![1,1,-1], ![1,1,1], ![1,2,0],
    ![2,0,0], ![2,1,0]]

def vertices3 : Finset ZPoint3 := univ.image vertex3

def nonvertices3 : Finset ZPoint3 :=
  {![0,0,0], ![1,0,0], ![0,1,0], ![1,1,0], ![0,0,1]}

def realPoint3 (p : ZPoint3) : Point3 := fun i => p i

theorem realPoint3_injective : Function.Injective realPoint3 := by
  intro p q he
  funext i
  have h : (p i : ℝ) = (q i : ℝ) := congrFun he i
  exact_mod_cast h

def dot3 (n p : ZPoint3) : ℤ := ∑ i, n i * p i

noncomputable def hull3 : Set Point3 :=
  convexHull ℝ (realPoint3 '' (↑vertices3 : Set ZPoint3))

theorem vertex3_mem_vertices3 (i : Fin 18) : vertex3 i ∈ vertices3 :=
  mem_image_of_mem _ (mem_univ _)

theorem vertices3_card : vertices3.card = 18 := by decide +kernel

theorem nonvertices3_card : nonvertices3.card = 5 := by decide +kernel

theorem vertices3_nonvertices3_disjoint : Disjoint vertices3 nonvertices3 := by decide +kernel


/-- Real evaluation of the integral supporting functional. -/
noncomputable def linearDot3 (n : ZPoint3) : Point3 →ₗ[ℝ] ℝ :=
  ∑ i : Fin 3, (n i : ℝ) • LinearMap.proj i

theorem linearDot3_realPoint3 (n p : ZPoint3) :
    linearDot3 n (realPoint3 p) = (dot3 n p : ℝ) := by
  simp [linearDot3, realPoint3, dot3]

/-- Eight supporting inequalities suffice to exclude every unwanted point of the box. -/
private def cuts3 : Fin 8 → ZPoint3 × ℤ :=
  ![(![-1,-1,-1],1), (![-1,1,-1],2), (![0,1,1],2), (![1,-1,-1],2),
    (![1,1,-1],3), (![1,-1,1],2), (![-1,1,1],2), (![1,0,1],2)]

private theorem cuts3_valid : ∀ (j : Fin 8) (i : Fin 18),
    dot3 (cuts3 j).1 (vertex3 i) ≤ (cuts3 j).2 := by decide +kernel

private theorem hull3_satisfies_cut (j : Fin 8) {p : Point3} (hp : p ∈ hull3) :
    linearDot3 (cuts3 j).1 p ≤ ((cuts3 j).2 : ℝ) := by
  refine convexHull_min ?_ (convex_halfSpace_le (linearDot3 (cuts3 j).1).isLinear _) hp
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  change linearDot3 (cuts3 j).1 (realPoint3 (vertex3 i)) ≤ _
  rw [linearDot3_realPoint3]
  exact_mod_cast cuts3_valid j i

private def upper3 : ZPoint3 := ![2,2,1]

private theorem vertex3_bounds : ∀ (i : Fin 18) (j : Fin 3),
    -1 ≤ vertex3 i j ∧ vertex3 i j ≤ upper3 j := by decide +kernel

private theorem hull3_bounds {p : Point3} (hp : p ∈ hull3) :
    ∀ j : Fin 3, (-1 : ℝ) ≤ p j ∧ p j ≤ (upper3 j : ℝ) := by
  let box : Set Point3 := Set.pi Set.univ (fun j : Fin 3 => Set.Icc (-1 : ℝ) (upper3 j : ℝ))
  have hc : Convex ℝ box := convex_pi (fun _ _ => convex_Icc _ _)
  have hs : realPoint3 '' (↑vertices3 : Set ZPoint3) ⊆ box := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    intro j _
    have he := vertex3_bounds i j
    change (-1 : ℝ) ≤ (vertex3 i j : ℝ) ∧ (vertex3 i j : ℝ) ≤ (upper3 j : ℝ)
    exact ⟨by exact_mod_cast he.1, by exact_mod_cast he.2⟩
  exact fun j => convexHull_min hs hc hp j (Set.mem_univ _)

private def boxPoint3 (i : Fin 4 × Fin 4 × Fin 3) : ZPoint3 :=
  ![(i.1.val : ℤ)-1, (i.2.1.val : ℤ)-1, (i.2.2.val : ℤ)-1]

private theorem exists_boxPoint3 {p : ZPoint3}
    (h : ∀ j, -1 ≤ p j ∧ p j ≤ upper3 j) :
    ∃ i, boxPoint3 i = p := by
  have h₀ := h 0
  have h₁ := h 1
  have h₂ := h 2
  change -1 ≤ p 0 ∧ p 0 ≤ 2 at h₀
  change -1 ≤ p 1 ∧ p 1 ≤ 2 at h₁
  change -1 ≤ p 2 ∧ p 2 ≤ 1 at h₂
  refine ⟨(⟨(p 0+1).toNat, by omega⟩,⟨(p 1+1).toNat, by omega⟩,
    ⟨(p 2+1).toNat, by omega⟩),?_⟩
  funext i
  fin_cases i
  · change ((p 0+1).toNat : ℤ)-1 = p 0
    omega
  · change ((p 1+1).toNat : ℤ)-1 = p 1
    omega
  · change ((p 2+1).toNat : ℤ)-1 = p 2
    omega

set_option maxRecDepth 10000 in
private theorem cuts3_box : ∀ i : Fin 4 × Fin 4 × Fin 3,
    (∀ j : Fin 8, dot3 (cuts3 j).1 (boxPoint3 i) ≤ (cuts3 j).2) →
    boxPoint3 i ∈ vertices3 ∨ boxPoint3 i ∈ nonvertices3 := by decide +kernel

theorem lattice_mem_hull3_only (p : ZPoint3) (hp : realPoint3 p ∈ hull3) :
    p ∈ vertices3 ∨ p ∈ nonvertices3 := by
  obtain ⟨i,rfl⟩ := exists_boxPoint3 (p := p) fun j => by
    have h := hull3_bounds hp j
    change (-1 : ℝ) ≤ (p j : ℝ) ∧ (p j : ℝ) ≤ (upper3 j : ℝ) at h
    exact ⟨by exact_mod_cast h.1, by exact_mod_cast h.2⟩
  apply cuts3_box
  intro j
  have h := hull3_satisfies_cut j hp
  rw [linearDot3_realPoint3] at h
  exact_mod_cast h


theorem realPoint3_mem_hull3_of_vertex {p : ZPoint3} (hp : p ∈ vertices3) :
    realPoint3 p ∈ hull3 :=
  subset_convexHull ℝ _ ⟨p, hp, rfl⟩

private def midpointPoint3 : Fin 5 → ZPoint3 :=
  ![![0,0,0], ![1,0,0], ![0,1,0], ![1,1,0], ![0,0,1]]

private def midpointEnds3 : Fin 5 → Fin 18 × Fin 18 :=
  ![(0,13), (4,17), (1,15), (9,16), (0,14)]

private theorem midpointPoint3_image : nonvertices3 = univ.image midpointPoint3 := by decide +kernel

private theorem midpointEnds3_valid : ∀ i : Fin 5,
    (midpointEnds3 i).1 ≠ (midpointEnds3 i).2 ∧
    ∀ j : Fin 3, vertex3 (midpointEnds3 i).1 j + vertex3 (midpointEnds3 i).2 j =
      2 * midpointPoint3 i j := by decide +kernel

/-- The five extra points are midpoints of distinct listed generators. -/
theorem nonvertices3_midpoint {p : ZPoint3} (hp : p ∈ nonvertices3) :
    ∃ a b : Fin 18, a ≠ b ∧
      (1/2 : ℝ) • realPoint3 (vertex3 a) + (1/2 : ℝ) • realPoint3 (vertex3 b) = realPoint3 p := by
  rw [midpointPoint3_image] at hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  refine ⟨(midpointEnds3 i).1,(midpointEnds3 i).2,(midpointEnds3_valid i).1,?_⟩
  funext j
  have he := (midpointEnds3_valid i).2 j
  have hcast : ((vertex3 (midpointEnds3 i).1 j : ℤ) : ℝ) +
      (vertex3 (midpointEnds3 i).2 j : ℝ) = 2 * (midpointPoint3 i j : ℝ) := by exact_mod_cast he
  change (1/2 : ℝ) * (vertex3 (midpointEnds3 i).1 j : ℝ) +
    (1/2 : ℝ) * (vertex3 (midpointEnds3 i).2 j : ℝ) =
    (midpointPoint3 i j : ℝ)
  linarith

/-- Exact lattice point set of the hull of the eighteen generators. -/
theorem lattice_mem_hull3_iff (p : ZPoint3) :
    realPoint3 p ∈ hull3 ↔ p ∈ vertices3 ∨ p ∈ nonvertices3 := by
  constructor
  · exact lattice_mem_hull3_only p
  · rintro (hp | hp)
    · exact realPoint3_mem_hull3_of_vertex hp
    · obtain ⟨a,b,_,he⟩ := nonvertices3_midpoint hp
      rw [← he]
      exact (convex_convexHull ℝ _)
        (realPoint3_mem_hull3_of_vertex (vertex3_mem_vertices3 a))
        (realPoint3_mem_hull3_of_vertex (vertex3_mem_vertices3 b))
        (by norm_num) (by norm_num) (by norm_num)

theorem lattice_points_hull3 :
    {p : ZPoint3 | realPoint3 p ∈ hull3} = (↑(vertices3 ∪ nonvertices3) : Set ZPoint3) := by
  ext p
  exact (lattice_mem_hull3_iff p).trans mem_union.symm

#print axioms lattice_mem_hull3_iff
#print axioms nonvertices3_midpoint

end KiwiLean.Wave2_6
