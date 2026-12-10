module
public import KiwiLean.Wave2_6Complete
public import KiwiLean.Wave2_6Line
public import KiwiLean.Wave2_6Planar
import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.NormNum

@[expose] public section
namespace KiwiLean.Wave2_6

/-- The two endpoints and the five intermediate integer points. -/
def vertices1 : Finset (LatticePoint 1) := {![0],![6]}
def nonvertices1 : Finset (LatticePoint 1) := {![1],![2],![3],![4],![5]}

theorem one_certificate : LatticeHullCertificate vertices1 nonvertices1 := by
  let L : ℝ ≃ₗ[ℝ] (Fin 1 → ℝ) := (LinearEquiv.funUnique (Fin 1) ℝ ℝ).symm
  have he (z : LatticePoint 1) : standardLattice z = L (z 0:ℝ) := by
    funext j
    have e : j = 0 := Subsingleton.elim _ _
    subst j
    rfl
  have hpt : @standardLattice 1 '' (vertices1 : Set (LatticePoint 1)) = L '' ({0,6}:Set ℝ) := by
    ext x
    simp [vertices1,he]
  have hHull : convexHull ℝ (@standardLattice 1 '' (vertices1 : Set (LatticePoint 1))) =
      L '' Set.Icc (0:ℝ) 6 := by
    have H := L.toLinearMap.image_convexHull ({0,6}:Set ℝ)
    change L '' convexHull ℝ ({0,6}:Set ℝ) = convexHull ℝ (L '' ({0,6}:Set ℝ)) at H
    rw [hpt,← H,convexHull_pair,segment_eq_Icc (by norm_num)]
  refine ⟨by simp [vertices1],by decide +kernel,?_,?_⟩
  · rw [hHull,← image_extremePoints L,Set.extremePoints_Icc (by norm_num),hpt]
  · intro z
    rw [hHull,he,L.injective.mem_set_image]
    have hz (x : ℤ) : z = ![x] ↔ z 0 = x := by
      constructor
      · intro H
        subst z
        rfl
      · intro e
        funext i
        have h : i=0 := Subsingleton.elim _ _
        subst i
        exact e
    simp only [vertices1,nonvertices1,Finset.mem_insert,Finset.mem_singleton,
      Set.mem_Icc,hz]
    norm_cast
    omega

private theorem greatest_of_helly_and_attained {d k m : ℕ}
    (ht : IsHellyBound (@standardLattice d) k m) (hm : m ∈ attainableVertexCounts d k) :
    IsGreatest (attainableVertexCounts d k) m := by
  refine ⟨hm,?_⟩
  rintro _ ⟨V,X,h,rfl,hk⟩
  have ht' : IsHellyBound (@standardLattice d) X.card m := hk.symm ▸ ht
  exact card_le_hellyBound standardLattice_injective (convex_convexHull ℝ _) V X
    h.nonempty h.disjoint
    (fun p hp => h.extreme_eq.symm ▸ ⟨p,hp,rfl⟩) h.lattice_mem ht'

theorem exact_one : IsGreatest (attainableVertexCounts 1 5) 2 :=
  greatest_of_helly_and_attained standard_helly_five_one.1
    ⟨vertices1,nonvertices1,one_certificate,by decide +kernel,by decide +kernel⟩

theorem exact_two : IsGreatest (attainableVertexCounts 2 5) 7 :=
  greatest_of_helly_and_attained plane_helly_upper
    ⟨vertices2,nonvertices2,⟨by rw [← Finset.card_pos,vertices2_card]; decide,
      vertices2_nonvertices2_disjoint,hull2_extremePoints,lattice_mem_hull2_iff⟩,
      vertices2_card,nonvertices2_card⟩

/-- Both five-point extremal quantities in every positive dimension. -/
theorem five_point_lattice_helly_all_positive {d : ℕ} (hd : 0 < d) :
    let m := if d = 1 then 2 else if d = 2 then 7 else if d = 3 then 18 else 2^(d+1)+5
    IsLeast {t : ℕ | IsHellyBound (@standardLattice d) 5 t} m ∧
      IsGreatest (attainableVertexCounts d 5) m := by
  by_cases h1 : d=1
  · subst d
    exact ⟨standard_helly_five_one,exact_one⟩
  by_cases h2 : d=2
  · subst d
    exact ⟨plane_helly_five,exact_two⟩
  simpa only [h1,h2,ite_false] using five_point_lattice_helly (show 3 ≤ d by omega)

#print axioms five_point_lattice_helly_all_positive
end KiwiLean.Wave2_6
