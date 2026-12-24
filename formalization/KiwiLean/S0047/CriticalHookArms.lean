import KiwiLean.S0047.CriticalHookCorners

/-! A self-conjugate retained subdiagram in an actual staircase is recovered
from the row lengths of its missing upper-half part. The total of these arm
decreases is exactly half the sum of removed and missing-diagonal cells. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

def armStart (μ : YoungDiagram) (i : ℕ) := max i (μ.rowLen i)
def armDrop (m : ℕ) (μ : YoungDiagram) (i : ℕ) := m-i-armStart μ i
def upperDeleted (m : ℕ) (μ : YoungDiagram) :=
  (deleted m μ).filter (fun x=>x.1 ≤ x.2)
def diagonalDeleted (m : ℕ) (μ : YoungDiagram) :=
  (deleted m μ).filter (fun x=>x.1=x.2)

theorem mem_upper_deleted {m i j : ℕ} {μ : YoungDiagram} :
    (i,j)∈upperDeleted m μ ↔ armStart μ i ≤ j ∧ i+j < m := by
  rw [upperDeleted,Finset.mem_filter,deleted,Finset.mem_sdiff]
  change (( (i,j) ∈ staircase m ∧ (i,j) ∉ μ) ∧ i ≤ j) ↔ _
  rw [mem_staircase,YoungDiagram.mem_iff_lt_rowLen]
  simp only [armStart,max_le_iff]
  omega

theorem armStart_bound {m i : ℕ} {μ : YoungDiagram} (bound : μ ≤ staircase m)
    (hi : i < (m+1)/2) : armStart μ i ≤ m-i := by
  apply max_le (by omega)
  by_contra! h
  have H := mem_staircase.mp (bound (YoungDiagram.mem_iff_lt_rowLen.mpr h))
  omega

def upperSlots (m : ℕ) (μ : YoungDiagram) :
    (Σ i : Fin ((m+1)/2), Fin (armDrop m μ i)) ≃ ↥(upperDeleted m μ) where
  toFun := by
    rintro ⟨⟨i,hi⟩,⟨k,hk⟩⟩
    refine ⟨(i,armStart μ i + k),mem_upper_deleted.mpr ⟨by omega,?_⟩⟩
    change k < m-i-armStart μ i at hk
    omega
  invFun := by
    rintro ⟨⟨i,j⟩,h⟩
    have a := (mem_upper_deleted.mp h).1
    have b := (mem_upper_deleted.mp h).2
    have le : i ≤ j := (le_max_left _ _).trans a
    refine ⟨⟨i,by omega⟩,⟨j-armStart μ i,?_⟩⟩
    change j-armStart μ i < m-i-armStart μ i
    omega
  left_inv := by
    rintro ⟨⟨i,hi⟩,⟨k,hk⟩⟩
    refine Sigma.ext (by rfl) ?_
    apply heq_of_eq
    apply Fin.ext
    dsimp
    omega
  right_inv := by
    rintro ⟨⟨i,j⟩,h⟩
    apply Subtype.ext
    refine Prod.ext (by rfl) ?_
    change armStart μ i+(j-armStart μ i)=j
    have := (mem_upper_deleted.mp h).1
    omega

theorem card_upper {m : ℕ} (μ : YoungDiagram) :
    (upperDeleted m μ).card = ∑i : Fin ((m+1)/2), armDrop m μ i := by
  simpa only [Fintype.card_coe,Fintype.card_sigma,Fintype.card_fin] using
    (Fintype.card_congr (upperSlots m μ)).symm

theorem self_swap {μ : YoungDiagram} (s : μ.transpose=μ) (i j : ℕ) :
    (i,j) ∈ μ ↔ (j,i) ∈ μ := by
  calc
    (i,j) ∈ μ ↔ (i,j) ∈ μ.transpose := by rw [s]
    _ ↔ _ := YoungDiagram.mem_transpose

theorem deleted_swap {m : ℕ} {μ : YoungDiagram} (s : μ.transpose=μ) (x : Cell) :
    x ∈ deleted m μ ↔ x.swap ∈ deleted m μ := by
  rcases x with ⟨i,j⟩
  change (i,j) ∈ deleted m μ ↔ (j,i) ∈ deleted m μ
  simp only [deleted,Finset.mem_sdiff,YoungDiagram.mem_cells,mem_staircase]
  rw [self_swap s i j,add_comm i j]

theorem total_arm_decrease {m : ℕ} {μ : YoungDiagram} (s : μ.transpose=μ) :
    2*(∑i : Fin ((m+1)/2),armDrop m μ i) =
      (deleted m μ).card+(diagonalDeleted m μ).card := by
  let D := deleted m μ
  have E : (D.filter (fun x=>x.1<x.2)).card = (D.filter (fun x=>x.2<x.1)).card := by
    apply Finset.card_nbij' Prod.swap Prod.swap
    · rintro ⟨i,j⟩ h
      obtain ⟨d,a⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(deleted_swap s _).mp d,a⟩
    · rintro ⟨i,j⟩ h
      obtain ⟨d,a⟩:=Finset.mem_filter.mp h
      exact Finset.mem_filter.mpr ⟨(deleted_swap s _).mp d,a⟩
    · exact fun _ _=>rfl
    · exact fun _ _=>rfl
  have P := D.card_filter_add_card_filter_not (fun x=>x.1≤x.2)
  have Q := (D.filter (fun x=>x.1≤x.2)).card_filter_add_card_filter_not (fun x=>x.1=x.2)
  have A : (D.filter (fun x=>x.1≤x.2)).filter (fun x=>x.1=x.2) = diagonalDeleted m μ := by
    ext x
    simp only [diagonalDeleted,Finset.mem_filter,D]
    exact ⟨fun h=>⟨h.1.1,h.2⟩,fun h=>⟨⟨h.1,by omega⟩,h.2⟩⟩
  have B : (D.filter (fun x=>x.1≤x.2)).filter (fun x=>¬x.1=x.2) =
      D.filter (fun x=>x.1<x.2) := by
    ext x
    simp only [Finset.mem_filter]
    exact ⟨fun h=>⟨h.1.1,by omega⟩,fun h=>⟨⟨h.1,by omega⟩,by omega⟩⟩
  rw [A,B] at Q
  simp only [not_le] at P
  rw [←card_upper]
  change 2*(D.filter (fun x=>x.1≤x.2)).card=D.card+(diagonalDeleted m μ).card
  omega

theorem arm_code_injective {m : ℕ} {μ ν : YoungDiagram}
    (B : μ ≤ staircase m) (C : ν ≤ staircase m) (s : μ.transpose=μ) (t : ν.transpose=ν)
    (same : ∀i : Fin ((m+1)/2), armDrop m μ i=armDrop m ν i) : μ=ν := by
  have upper (i j : ℕ) (on : i≤j) : (i,j)∈μ ↔ (i,j)∈ν := by
    by_cases inD : i+j < m
    · have h : i < (m+1)/2 := by omega
      have E := same ⟨i,h⟩
      change m-i-armStart μ i=m-i-armStart ν i at E
      have X:=armStart_bound B h
      have Y:=armStart_bound C h
      have e : armStart μ i=armStart ν i := by omega
      simp only [YoungDiagram.mem_iff_lt_rowLen]
      unfold armStart at e
      omega
    · constructor
      · intro hit
        exact (inD (mem_staircase.mp (B hit))).elim
      · intro hit
        exact (inD (mem_staircase.mp (C hit))).elim
  apply SetLike.ext
  rintro ⟨i,j⟩
  by_cases a : i≤j
  · exact upper i j a
  · exact (self_swap s i j).trans ((upper j i (by omega)).trans (self_swap t j i))

#print axioms upperSlots
#print axioms total_arm_decrease
#print axioms arm_code_injective
end
end KiwiLean.S0047.CriticalHook
