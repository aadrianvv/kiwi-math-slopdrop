module

public import KiwiLean.SpeyerP2bcSupport.P2bRelabelTropicalEuler
public import KiwiLean.SpeyerP2bcSupport.P2bFaceKTerm

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators

variable {U I : Type*} [Fintype U] [DecidableEq U] [Fintype I]

noncomputable def doubleTags (F : Finset U) : Finset (Bool×U) :=
  F.image (fun i=>(true,i))∪F.image (fun i=>(false,i))

omit [Fintype U] in
theorem doubleTags_subset_iff (F : Finset U) (T : Finset (Bool×U)) :
    doubleTags F⊆T ↔ ∀ i∈F,(true,i)∈T ∧ (false,i)∈T := by
  rw [doubleTags,Finset.union_subset_iff]
  simp only [Finset.image_subset_iff]
  exact ⟨fun h i hi=>⟨h.1 i hi,h.2 i hi⟩,fun h=>⟨fun i hi=>(h i hi).1,fun i hi=>(h i hi).2⟩⟩

def coarseTagProduct (X : U→ℚ) (T : Finset (Bool×U)) : ℚ :=
  ∏ i, ((if (true,i)∈T then 1 else 1-X i)*(if (false,i)∈T then 1 else 1-X i))

def doubleTagProduct (X : U→ℚ) (T : Finset (Bool×U)) : ℚ :=
  ∏ i, ((if (true,i)∈T ∧ (false,i)∈T then X i else 0)+(1-X i))

theorem coarse_double_products_equal (X : U→ℚ) (T : Finset (Bool×U))
    (h : ∀ i : U,(true,i)∈T ∨ (false,i)∈T) :
    coarseTagProduct X T=doubleTagProduct X T := by
  unfold coarseTagProduct doubleTagProduct
  apply Finset.prod_congr rfl
  intro i _
  by_cases A : (true,i)∈T <;> by_cases B : (false,i)∈T
  · simp [A,B]
  · simp [A,B]
  · simp [A,B]
  · exact False.elim ((h i).elim A B)

theorem tag_weight_partition (tag : I→Finset (Bool×U)) (w : I→ℚ) (f : Finset (Bool×U)→ℚ) :
    ∑ i,w i * f (tag i) =
      ∑ T : Finset (Bool×U),(∑ i,if tag i=T then w i else 0)*f T := by
  calc
    _ = ∑ i,∑ T : Finset (Bool×U),(if tag i=T then w i else 0)*f T := by
      apply Finset.sum_congr rfl
      intro i _
      rw [Finset.sum_eq_single (tag i)]
      · simp
      · intro T _ h; simp [h.symm]
      · simp
    _ = _ := by rw [Finset.sum_comm]; simp only [Finset.sum_mul]

theorem doubleTagProduct_expansion (X : U→ℚ) (T : Finset (Bool×U)) :
    doubleTagProduct X T=∑ F : Finset U,(if doubleTags F⊆T then 1 else 0)*faceKTerm X F := by
  unfold doubleTagProduct
  rw [Fintype.prod_add]
  apply Finset.sum_congr rfl
  intro F _
  change (∏ i∈F,(if (true,i)∈T ∧ (false,i)∈T then X i else 0)) *
      (∏ i∈Fᶜ,(1-X i)) = _
  rw [Finset.compl_eq_univ_sdiff]
  by_cases H : doubleTags F⊆T
  · have H₁ := (doubleTags_subset_iff F T).mp H
    simp only [H,ite_true,one_mul,faceKTerm]
    congr 1
    exact Finset.prod_congr rfl (fun i hi=>ite_eq_left (H₁ i hi))
  · simp only [H,ite_false,zero_mul]
    have J := not_forall.mp (fun h=>H ((doubleTags_subset_iff F T).mpr h))
    obtain ⟨i,hi⟩ := J
    have hiF : i∈F := by by_contra! hn; exact hi (fun p=>(hn p).elim)
    have nTag : ¬((true,i)∈T ∧ (false,i)∈T) := fun h=>hi (fun _=>h)
    rw [Finset.prod_eq_zero hiF (ite_eq_right nTag),zero_mul]

theorem exact_tag_zero_removes_missing (X : U→ℚ) (tag : I→Finset (Bool×U)) (w : I→ℚ)
    (hZero : ∀ T : Finset (Bool×U),
      (∃ i : U,(true,i)∉T ∧ (false,i)∉T)→(∑ i,if tag i=T then w i else 0)=0) :
    (∑ i,w i*coarseTagProduct X (tag i)) =
      ∑ F : Finset U,(∑ i, (if doubleTags F⊆tag i then 1 else 0)*w i)*faceKTerm X F := by
  calc
    _ = ∑ i,w i*doubleTagProduct X (tag i) := by
      rw [tag_weight_partition (f:=coarseTagProduct X),tag_weight_partition (f:=doubleTagProduct X)]
      apply Finset.sum_congr rfl
      intro T _
      by_cases H : ∀ i : U,(true,i)∈T ∨ (false,i)∈T
      · rw [coarse_double_products_equal X T H]
      · push Not at H
        rw [hZero T H,zero_mul,zero_mul]
    _ = _ := by
      simp only [doubleTagProduct_expansion,Finset.mul_sum]
      rw [Finset.sum_comm]
      apply Finset.sum_congr rfl
      intro F _
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro i _
      ring

theorem exact_tag_capture_condition (T Q : Finset (Bool×U)) :
    (T⊆Q ∧ Disjoint (Finset.univ\T) Q) ↔ Q=T := by
  constructor
  · rintro ⟨h₁,h₂⟩
    apply subset_antisymm ?_ h₁
    intro x hx
    by_contra hn
    exact Finset.disjoint_left.mp h₂ (by simp [hn]) hx
  · rintro rfl
    exact ⟨Subset.rfl,Finset.disjoint_left.mpr (fun x hx ht=>(Finset.mem_sdiff.mp hx).2 ht)⟩

#print axioms exact_tag_zero_removes_missing
end KiwiLean.Speyer.Structure.Cells
