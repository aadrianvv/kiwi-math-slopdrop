module
public import KiwiLean.Wave2_6Extreme
public import KiwiLean.Wave2_6Split
import Mathlib.Analysis.Convex.Combination
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

@[expose] public section
namespace KiwiLean.Wave2_6
open Finset

abbrev ZPoint2 := Fin 2 → ℤ
abbrev Point2 := Fin 2 → ℝ

def vertex2 : Fin 7 → ZPoint2 :=
  ![![1,2],![2,0],![3,0],![4,1],![3,3],![2,4],![1,3]]

def vertices2 : Finset ZPoint2 := univ.image vertex2

def extra2 : Fin 5 → ZPoint2 := ![![2,1],![2,2],![2,3],![3,1],![3,2]]

def nonvertices2 : Finset ZPoint2 := univ.image extra2

def dot2 (n p : ZPoint2) : ℤ := ∑ i, n i*p i

noncomputable def hull2 : Set Point2 :=
  convexHull ℝ (@standardLattice 2 '' (vertices2 : Set ZPoint2))

theorem vertices2_card : vertices2.card = 7 := by decide +kernel
theorem nonvertices2_card : nonvertices2.card = 5 := by decide +kernel
theorem vertices2_nonvertices2_disjoint : Disjoint vertices2 nonvertices2 := by decide +kernel

private def cuts2 : Fin 7 → ZPoint2 × ℤ :=
  ![(![-2,-1],-4),(![0,-1],0),(![1,-1],3),(![2,1],9),(![1,1],6),(![-1,1],2),(![-1,0],-1)]

private theorem cuts2_valid : ∀ (j i : Fin 7), dot2 (cuts2 j).1 (vertex2 i) ≤ (cuts2 j).2 := by decide +kernel

private theorem hull2_satisfies_cut (j : Fin 7) {p : Point2} (hp : p ∈ hull2) :
    exposingFunctional (cuts2 j).1 p ≤ ((cuts2 j).2 : ℝ) := by
  refine convexHull_min ?_ (convex_halfSpace_le (exposingFunctional (cuts2 j).1).isLinear _) hp
  rintro _ ⟨u,hu,rfl⟩
  obtain ⟨i,_,rfl⟩ := mem_image.mp hu
  change exposingFunctional (cuts2 j).1 (fun k => (vertex2 i k:ℝ)) ≤ _
  rw [exposingFunctional_cast]
  exact_mod_cast cuts2_valid j i

private theorem vertex2_bounds : ∀ (i : Fin 7) (j : Fin 2),
    0 ≤ vertex2 i j ∧ vertex2 i j ≤ 4 := by decide +kernel

private theorem hull2_bounds {p : Point2} (hp : p ∈ hull2) :
    ∀ j : Fin 2, (0:ℝ) ≤ p j ∧ p j ≤ 4 := by
  let box : Set Point2 := Set.pi Set.univ (fun _ : Fin 2 => Set.Icc (0:ℝ) 4)
  have hc : Convex ℝ box := convex_pi (fun _ _ => convex_Icc _ _)
  have hs : @standardLattice 2 '' (vertices2 : Set ZPoint2) ⊆ box := by
    rintro _ ⟨v,hv,rfl⟩
    obtain ⟨i,_,rfl⟩ := mem_image.mp hv
    intro j _
    have he := vertex2_bounds i j
    change (0:ℝ) ≤ (vertex2 i j:ℝ) ∧ (vertex2 i j:ℝ) ≤ 4
    exact ⟨by exact_mod_cast he.1,by exact_mod_cast he.2⟩
  exact fun j => convexHull_min hs hc hp j (Set.mem_univ _)

private def boxPoint2 (i : Fin 5 × Fin 5) : ZPoint2 := ![(i.1.val:ℤ),(i.2.val:ℤ)]

private theorem exists_boxPoint2 {p : ZPoint2}
    (h : ∀ j, 0 ≤ p j ∧ p j ≤ 4) : ∃ i, boxPoint2 i = p := by
  have h₀ := h 0
  have h₁ := h 1
  refine ⟨(⟨(p 0).toNat,by omega⟩,⟨(p 1).toNat,by omega⟩),?_⟩
  funext j
  fin_cases j
  · change ((p 0).toNat:ℤ) = p 0
    omega
  · change ((p 1).toNat:ℤ) = p 1
    omega

private theorem cuts2_box : ∀ i : Fin 5 × Fin 5,
    (∀ j : Fin 7, dot2 (cuts2 j).1 (boxPoint2 i) ≤ (cuts2 j).2) →
    boxPoint2 i ∈ vertices2 ∨ boxPoint2 i ∈ nonvertices2 := by decide +kernel

private theorem lattice_mem_hull2_only (p : ZPoint2) (hp : standardLattice p ∈ hull2) :
    p ∈ vertices2 ∨ p ∈ nonvertices2 := by
  obtain ⟨i,rfl⟩ := exists_boxPoint2 (p := p) (fun j => by
    have H := hull2_bounds hp j
    change (0:ℝ) ≤ (p j:ℝ) ∧ (p j:ℝ) ≤ 4 at H
    exact ⟨by exact_mod_cast H.1,by exact_mod_cast H.2⟩)
  apply cuts2_box
  intro j
  have H := hull2_satisfies_cut j hp
  change exposingFunctional (cuts2 j).1 (fun k => (boxPoint2 i k:ℝ)) ≤ _ at H
  rw [exposingFunctional_cast] at H
  exact_mod_cast H

private noncomputable def weights2 : Fin 5 → Fin 7 → ℝ :=
 ![![1/2,0,1/2,0,0,0,0], ![2/5,1/5,0,0,2/5,0,0], ![0,1/4,0,0,0,3/4,0],
   ![1/5,1/5,0,3/5,0,0,0], ![0,0,1/3,0,2/3,0,0]]

private theorem weights2_nonneg (j : Fin 5) (i : Fin 7) : 0 ≤ weights2 j i := by
  fin_cases j <;> fin_cases i <;> norm_num [weights2]

private theorem weights2_sum (j : Fin 5) : ∑ i, weights2 j i = 1 := by
  fin_cases j <;> norm_num [Fin.sum_univ_succ, weights2]

private theorem weights2_eq (j : Fin 5) :
    ∑ i, weights2 j i • standardLattice (vertex2 i) = standardLattice (extra2 j) := by
  funext k
  fin_cases j <;> fin_cases k <;>
    norm_num [Finset.sum_apply,Fin.sum_univ_succ,weights2,standardLattice,vertex2,extra2,Pi.smul_apply,smul_eq_mul]

theorem lattice_mem_hull2_iff (p : ZPoint2) :
    standardLattice p ∈ hull2 ↔ p ∈ vertices2 ∨ p ∈ nonvertices2 := by
  constructor
  · exact lattice_mem_hull2_only p
  · rintro (hv | hx)
    · exact subset_convexHull ℝ _ ⟨p,hv,rfl⟩
    · obtain ⟨j,_,rfl⟩ := mem_image.mp hx
      rw [← weights2_eq]
      exact (convex_convexHull ℝ _).sum_mem
        (fun i _ => weights2_nonneg j i) (weights2_sum j)
        (fun i _ => subset_convexHull ℝ _ ⟨_,mem_image_of_mem _ (mem_univ i),rfl⟩)

private def normal2 : Fin 7 → ZPoint2 := ![![-3,-1],![-2,-2],![1,-2],![3,0],![3,2],![0,2],![-2,1]]

private theorem normal2_valid : ∀ i j : Fin 7, vertex2 j ≠ vertex2 i →
    dot2 (normal2 i) (vertex2 j) < dot2 (normal2 i) (vertex2 i) := by decide +kernel

theorem hull2_extremePoints : hull2.extremePoints ℝ = standardLattice '' (vertices2 : Set ZPoint2) := by
  apply extremePoints_of_integer_exposures
  intro p hp
  obtain ⟨i,_,rfl⟩ := mem_image.mp hp
  refine ⟨normal2 i,?_⟩
  intro q hq hne
  obtain ⟨j,_,rfl⟩ := mem_image.mp hq
  exact normal2_valid i j hne

theorem plane_helly_lower {t : ℕ} (ht : IsHellyBound (@standardLattice 2) 5 t) : 7 ≤ t := by
  rw [← vertices2_card]
  have he (p : ZPoint2) (hp : p ∈ vertices2) :
      standardLattice p ∈ hull2.extremePoints ℝ := by
    rw [hull2_extremePoints]
    exact ⟨p,hp,rfl⟩
  have ht' : IsHellyBound (@standardLattice 2) nonvertices2.card t := by
    rwa [nonvertices2_card]
  exact card_le_hellyBound standardLattice_injective
    (convex_convexHull ℝ _) vertices2 nonvertices2
    (card_pos.mp (by rw [vertices2_card]; decide))
    vertices2_nonvertices2_disjoint he lattice_mem_hull2_iff ht'

#print axioms plane_helly_lower
end KiwiLean.Wave2_6
