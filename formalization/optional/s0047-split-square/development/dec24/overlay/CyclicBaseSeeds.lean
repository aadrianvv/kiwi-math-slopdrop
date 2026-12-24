import KiwiLean.S0047.CyclicNumericCore
import KiwiLean.S0047.CyclicBaseKernel
import KiwiLean.S0047.DominatingCyclic
import KiwiLean.S0047.SignMultiplicityLocation

/-! Sound primitive rules for the finite signed predecessor DAG. The column rule
uses the unique physical split sign together with the cyclic Saxl theorem, not
an unsigned-to-signed guess. -/
namespace KiwiLean.S0047.BaseCert
open OAI.Saxl Cut
noncomputable section

theorem point_between {μ : YoungDiagram} {v : List ℕ} (V : μ.rowLens=v) (n : ℕ) :
    Between n μ.rowLen (readRow v) (readRow v) := by
  intro i _
  simp [←V]

theorem domCode {m : ℕ} (hm : 1≤m) {v : List ℕ}
    (valid : validCode (tri m) v=true) (ok : domFits m v=true) :
    CodeSupport m v true := by
  refine ⟨valid,?_⟩
  intro μ V a
  apply dominating_symmetric_cyclic m hm a
  have E : μ.card = (staircase m).card := by simpa using (Fintype.card_congr a).symm
  have N := E.trans (staircase_card m)
  intro k
  by_cases small : k≤tri m
  · have H := of_decide_eq_true (List.all_eq_true.mp ok k (List.mem_range.mpr (by omega)))
    simpa only [rowPrefix,mass_eq,←V,readRow_rowLens,staircase_rowLen] using H
  · rw [rowPrefix_eq_card μ ((height_le_area μ).trans (show μ.card≤k by omega)),E]
    exact rowPrefix_le_card _ _

theorem stair_durfee (m : ℕ) : durfee (staircase m)=(m+1)/2 := by
  let f (i : ℕ) := (i,i)
  have H : ((staircase m).cells.filter fun x => x.1=x.2) =
      (Finset.range ((m+1)/2)).image f := by
    ext ⟨i,j⟩
    simp only [Finset.mem_filter,Finset.mem_image,Finset.mem_range,f,Prod.mk.injEq]
    change (((i,j) ∈ staircase m) ∧ i=j) ↔ _
    rw [mem_staircase]
    constructor
    · rintro ⟨he,rfl⟩;exact ⟨i,by omega,rfl,rfl⟩
    · rintro ⟨k,hk,rfl,rfl⟩;exact ⟨by omega,rfl⟩
  unfold durfee
  rw [H,Finset.card_image_of_injective _ (fun _ _ h=>congrArg Prod.fst h),Finset.card_range]

theorem columnCode {m : ℕ} (hm : 1≤m) {v : List ℕ}
    (valid : validCode (tri m) v=true) (one : readRow v 0=1) :
    CodeSupport m v (stairColumnFlip m) := by
  refine ⟨valid,?_⟩
  intro μ V a
  have C : μ.rowLen 0=1 := by simpa only [←V,readRow_rowLens] using one
  have zero := (self_conjugate_sign_location (staircase_transpose m) (stairTableau m) a C).2
  have F : signFlip (staircase m)=stairColumnFlip m := by
    simp only [signFlip,stairColumnFlip,staircase_card,stair_durfee,tri]
  rw [F] at zero
  rcases every_staircase_cyclic_some_sign m hm a with pos|neg
  · cases h : stairColumnFlip m
    · obtain ⟨f,nz⟩:=pos
      have H:=signedMultiplicity_of_cyclic a true f nz
      rw [h] at zero
      change signedMultiplicity (stairTableau m) a true=0 at zero
      omega
    · exact pos
  · cases h : stairColumnFlip m
    · exact neg
    · obtain ⟨f,nz⟩:=neg
      have H:=signedMultiplicity_of_cyclic a false f nz
      rw [h] at zero
      change signedMultiplicity (stairTableau m) a false=0 at zero
      omega

theorem kernelCode {m j : ℕ} {v : List ℕ} (valid : validCode (tri m) v=true)
    (ok : kernelFits m j (readRow v) (readRow v)=true) :
    ∀p,CodeSupport m v p := by
  intro p
  refine ⟨valid,?_⟩
  intro μ V a
  exact kernel_of_checked a (point_between V _) ok p

theorem horizontalCode {m : ℕ} {v old : List ℕ} {p : Bool}
    (valid : validCode (tri (m+1)) v=true) (prev : CodeSupport m old p)
    (ok : stripFits (tri (m+1)) 1 (readRow v) (readRow v) old=true) :
    CodeSupport (m+1) v p := by
  refine ⟨valid,?_⟩
  intro μ V a
  exact one_of_checked prev a (point_between V _) ok

theorem fourCode {m : ℕ} (hm : 1≤m) {v old : List ℕ}
    (valid : validCode (tri (m+2)) v=true) (prev : ∀p,CodeSupport m old p)
    (ok : stripFits (tri (m+2)) 4 (readRow v) (readRow v) old=true) :
    ∀p,CodeSupport (m+2) v p := by
  intro p
  refine ⟨valid,?_⟩
  intro μ V a
  exact four_of_checked hm prev a (point_between V _) ok p

#print axioms domCode
#print axioms columnCode
#print axioms kernelCode
#print axioms horizontalCode
#print axioms fourCode
end
end KiwiLean.S0047.BaseCert
