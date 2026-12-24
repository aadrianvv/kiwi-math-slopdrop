module

public import KiwiLean.SpeyerP2bcSupport.P2bCapCoupling
public import Mathlib.Analysis.Convex.Combination

@[expose] public section
namespace KiwiLean.Speyer.Structure.Penultimate
open Set
open scoped BigOperators
variable {A B X Y Z : Type*} [Fintype A] [Fintype B]
variable [AddCommGroup X] [Module ℝ X] [AddCommGroup Y] [Module ℝ Y]
variable [AddCommGroup Z] [Module ℝ Z]

/-- Clipping a product of marked 0–1 polytopes by the inequality that at
most one mark is used gives exactly the convex hull of eligible pairs.
We state the forward direction after arbitrary linear projections of
the two vertex lists, as used for forgetting the two marks in a cap. -/
theorem cap_mixture_mem_convexHull (u : A→ℝ) (v : B→ℝ)
    (a : A→X) (b : B→Y) (p : A→Bool) (q : B→Bool)
    (L : X →ₗ[ℝ] Z) (R : Y →ₗ[ℝ] Z)
    (hu : ∀ i,0≤u i) (hv : ∀ j,0≤v j)
    (su : ∑ i,u i=1) (sv : ∑ j,v j=1)
    (hc : (∑ i,if p i then u i else 0)+(∑ j,if q j then v j else 0)≤1) :
    L (∑ i,u i • a i) + R (∑ j,v j • b j) ∈
      convexHull ℝ {z | ∃ i j, ¬(p i=true ∧ q j=true) ∧ z=L (a i)+R (b j)} := by
  classical
  obtain ⟨k,hk,hrow,hcol,hforb⟩ := cap_mark_coupling u v p q hu hv su sv hc
  let d (ij : A×B) := k ij.1 ij.2
  have K : ∑ ij,d ij=1 := by rw [Fintype.sum_prod_type]; simp [d,hrow,su]
  have ex : ∃ ij : A×B, ¬(p ij.1=true ∧ q ij.2=true) := by
    by_contra! h
    have H : ∑ ij,d ij=0 := Finset.sum_eq_zero fun ij _=>(hforb _ _ (h ij).1 (h ij).2)
    rw [K] at H
    exact one_ne_zero H
  obtain ⟨ij₀,h₀⟩ := ex
  let P (ij : A×B) : Z := L (a ij.1)+R (b ij.2)
  let W (ij : A×B) : Z := if p ij.1=true ∧ q ij.2=true then P ij₀ else P ij
  apply mem_convexHull_of_exists_fintype d W (fun ij=>hk _ _) K
  · intro ij
    by_cases h : p ij.1=true ∧ q ij.2=true
    · exact ⟨ij₀.1,ij₀.2,h₀,ite_eq_left h⟩
    · exact ⟨ij.1,ij.2,h,ite_eq_right h⟩
  · have eq (ij : A×B) : d ij • W ij=d ij • P ij := by
      by_cases h : p ij.1=true ∧ q ij.2=true
      · change k ij.1 ij.2 • W ij = _
        rw [hforb _ _ h.1 h.2,zero_smul]
        change _ = k ij.1 ij.2 • P ij
        rw [hforb _ _ h.1 h.2,zero_smul]
      · simp [W,h]
    simp only [eq,P,smul_add,Finset.sum_add_distrib,map_sum,map_smul]
    congr 1
    · rw [Fintype.sum_prod_type]
      simp only [d,←Finset.sum_smul,hrow]
    · rw [Fintype.sum_prod_type,Finset.sum_comm]
      simp only [d,←Finset.sum_smul,hcol]

#print axioms cap_mixture_mem_convexHull
end KiwiLean.Speyer.Structure.Penultimate
