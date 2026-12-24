import KiwiLean.S0047.CriticalHookArmCount
import KiwiLean.S0047.CriticalHookArithmetic

/-! Exact (not asymptotic) arm costs. After deleting c diagonal cells, the
remaining head of the arm vector has sum (r-D_c)/2, with D_c the literal
integer cost used by the kernel-checked finite trace budget. -/
namespace KiwiLean.S0047.CriticalHook
open OAI.Saxl Finset
noncomputable section

theorem outside_diag (μ : YoungDiagram) : ∃i : ℕ,(i,i)∉μ := by
  refine ⟨μ.rowLen 0,?_⟩
  intro hit
  have H := μ.up_left_mem (Nat.zero_le _) (le_refl _) hit
  exact (Nat.lt_irrefl _) (YoungDiagram.mem_iff_lt_rowLen.mp H)

def innerDepth (μ : YoungDiagram) := Nat.find (outside_diag μ)
theorem diag_iff_below (μ : YoungDiagram) (i : ℕ) :
    (i,i)∈μ ↔ i < innerDepth μ := by
  constructor
  · intro h
    by_contra! no
    apply Nat.find_spec (outside_diag μ)
    exact μ.up_left_mem no no h
  · intro h
    by_contra no
    have := Nat.find_min' (outside_diag μ) no
    change innerDepth μ ≤ i at this
    omega

theorem innerDepth_bound {m : ℕ} {μ : YoungDiagram} (b : μ ≤ staircase m) :
    innerDepth μ ≤ armSlots m := by
  by_contra! no
  have h := mem_staircase.mp (b ((diag_iff_below μ _).mpr no))
  unfold armSlots at *
  omega

theorem diagonalDeleted_exact {m : ℕ} (μ : YoungDiagram) :
    (diagonalDeleted m μ).card = armSlots m-innerDepth μ := by
  have H : diagonalDeleted m μ=(Finset.Ico (innerDepth μ) (armSlots m)).image (fun i=>(i,i)) := by
    ext ⟨i,j⟩
    rw [diagonalDeleted,Finset.mem_filter,deleted,Finset.mem_sdiff]
    simp only [Finset.mem_image,Finset.mem_Ico,Prod.mk.injEq]
    change (((i,j) ∈ staircase m ∧ (i,j)∉μ) ∧ i=j) ↔ _
    constructor
    · rintro ⟨⟨outer,off⟩,rfl⟩
      have K:= mem_staircase.mp outer
      rw [diag_iff_below] at off
      exact ⟨i,⟨by omega,by unfold armSlots;omega⟩,rfl,rfl⟩
    · rintro ⟨k,⟨lo,hi⟩,rfl,rfl⟩
      unfold armSlots at hi
      exact ⟨⟨mem_staircase.mpr (by omega),fun hit=>by have:= (diag_iff_below μ _).mp hit;omega⟩,rfl⟩
  rw [H,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h),Nat.card_Ico]

theorem armDrop_tail {m i : ℕ} {μ : YoungDiagram} (h : innerDepth μ ≤ i) :
    armDrop m μ i=m-i-i := by
  have le : μ.rowLen i ≤ i := by
    by_contra! no
    have E:= (diag_iff_below μ i).mp (YoungDiagram.mem_iff_lt_rowLen.mpr no)
    omega
  simp only [armDrop,armStart,max_eq_left le]

theorem diagonalCost_add (m c : ℕ) : diagonalCost m c+c =
    if m%2=0 then 2*c*c+2*c else 2*c*c := by
  by_cases e:m%2=0
  · simp only [diagonalCost,ite_eq_left e];ring
  · simp only [diagonalCost,ite_eq_right e]
    cases c with
    | zero=>rfl
    | succ k=>rw [show 2*(k+1)-1=2*k+1 by omega];ring

theorem suffix_total (m c : ℕ) (hc:c≤armSlots m) :
    2*(∑i∈Finset.Ico (armSlots m-c) (armSlots m), (m-i-i))=diagonalCost m c+c := by
  induction c with
  | zero=>simp [diagonalCost]
  | succ c ih=>
    have h : armSlots m-(c+1) < armSlots m := by omega
    have t : armSlots m-(c+1)+1=armSlots m-c := by omega
    have J:=ih (by omega)
    rw [Finset.sum_eq_sum_Ico_succ_bot h,t,Nat.mul_add,J]
    rw [diagonalCost_add,diagonalCost_add]
    by_cases e : m%2=0
    · have r : m-(armSlots m-(c+1))-(armSlots m-(c+1))=2*c+2 := by
        unfold armSlots at *;omega
      rw [r,ite_eq_left e,ite_eq_left e];ring
    · have r : m-(armSlots m-(c+1))-(armSlots m-(c+1))=2*c+1 := by
        unfold armSlots at *;omega
      rw [r,ite_eq_right e,ite_eq_right e];ring

theorem head_cost_exact {m : ℕ} {μ : YoungDiagram} (b : μ≤staircase m) (s : μ.transpose=μ) :
    diagonalCost m (armSlots m-innerDepth μ) + 2*(∑i∈Finset.range (innerDepth μ), armDrop m μ i)
      =(deleted m μ).card := by
  have d:=innerDepth_bound b
  have T:= total_arm_decrease (m:=m) s
  rw [diagonalDeleted_exact,Fin.sum_univ_eq_sum_range] at T
  have tail : (∑i∈Finset.Ico (innerDepth μ) (armSlots m),armDrop m μ i)=
      ∑i∈Finset.Ico (innerDepth μ) (armSlots m),(m-i-i) := by
    apply Finset.sum_congr rfl
    exact fun i hi=>armDrop_tail (Finset.mem_Ico.mp hi).1
  have K := suffix_total m (armSlots m-innerDepth μ) (Nat.sub_le _ _)
  rw [show armSlots m-(armSlots m-innerDepth μ)=innerDepth μ by omega] at K
  have U:= Finset.sum_range_add_sum_Ico (armDrop m μ) d
  rw [tail] at U
  change 2*(∑i∈Finset.range (armSlots m),armDrop m μ i)=_ at T
  omega

#print axioms diagonalDeleted_exact
#print axioms suffix_total
#print axioms head_cost_exact
end
end KiwiLean.S0047.CriticalHook
