module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignFiberQuotient
public import KiwiLean.SpeyerP2bcSupport.P2bCoarsenedEulerClose

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem trueChoice_erase_subset {U : Type*} [DecidableEq U] (S T : Finset U) (e : U) :
    trueChoice (S.erase e) (T.erase e) ⊆ trueChoice S T := by
  intro x hx
  rcases Finset.mem_union.mp hx with h|h
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    exact Finset.mem_union_left _ (Finset.mem_image.mpr ⟨_,Finset.mem_of_mem_erase hi,rfl⟩)
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hS,hT⟩ := Finset.mem_sdiff.mp hi
    have H := Finset.mem_erase.mp hS
    exact Finset.mem_union_right _
      (Finset.mem_image.mpr ⟨_,Finset.mem_sdiff.mpr ⟨H.2,fun hi=>hT (Finset.mem_erase.mpr ⟨H.1,hi⟩)⟩,rfl⟩)

def tropicalAllowed (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ) (S T : Finset (Fin n)) : Prop :=
  T ⊆ S ∧ (globalRawDemand M w₁ w₂ (trueChoice S T)).Nonempty

theorem tropicalAllowed_erase (M : Matroid (Fin n)) (w₁ w₂ : Fin n→ℝ)
    (S T : Finset (Fin n)) (e : Fin n) (h : tropicalAllowed M w₁ w₂ S T) :
    tropicalAllowed M w₁ w₂ (S.erase e) (T.erase e) := by
  obtain ⟨hs,p,hp⟩ := h
  exact ⟨Finset.erase_subset_erase _ hs, p, fun x hx=>hp x (trueChoice_erase_subset S T e hx)⟩

theorem tropicalAllowed_of_independent (M : Matroid (Fin (n+1))) (w₁ w₂ : Fin (n+1)→ℝ)
    (hnl : ∀ i,M.IsNonloop i) (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    (S T : Finset (Fin (n+1))) (h : (diagonalDilworth M (fun i _=>hnl i)).Indep (S : Set (Fin (n+1))))
    (hT : T ⊆ S) :
    tropicalAllowed M w₁ w₂ S T := by
  have H := diagonalDilworth_indep M (fun i _=>hnl i) (S : Set (Fin (n+1)))
  have HI : diagonalDilworthIndep M (S : Set (Fin (n+1))) := H.mp h
  obtain ⟨p,hp⟩ := (diagonalIndependent_iff_tropical_realization M _ w₁ w₂ hgen).mp HI
  refine ⟨hT, p, ?_⟩
  intro x hx
  rcases Finset.mem_union.mp hx with ht|hf
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp ht
    exact (hp (hT hi)).1
  · obtain ⟨i,hi,rfl⟩ := Finset.mem_image.mp hf
    exact (hp (Finset.mem_sdiff.mp hi).1).2

theorem tropical_no_double_killed_fiber (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    {J S T : Finset (Fin (n+1))} {e : Fin (n+1)} (he : e ∈ S) (hj : e ∉ J)
    (hT : T ⊆ S \ insert e J) (h : liveFiber (tropicalAllowed M w₁ w₂) J (S.erase e) T) :
    liveFiber (tropicalAllowed M w₁ w₂) J S T ∨
      liveFiber (tropicalAllowed M w₁ w₂) J S (insert e T) := by
  obtain ⟨R,_,hcap⟩ := raw_capturing_cube_exists M w₁ w₂
  let l : Fin (n+1) → ℝ := fun _=>-R
  let u : Fin (n+1) → ℝ := fun _=>R
  let P := RawTropicalProfiles w₁ w₂ l u
  let : Fintype P := Fintype.ofFinite P
  let tag := rawChartTag M w₁ w₂ l u
  let wt := rawChartWeight w₁ w₂ l u
  let weight (Q : Finset (Bool × Fin (n+1))) : ℚ := ∑ i : P, if tag i=Q then wt i else 0
  let I (Q : Finset (Fin (n+1))) := (diagonalDilworth M (fun i _=>hnl i)).Indep (Q : Set (Fin (n+1)))
  refine tropical_fibers_injective_from_numerator (tropicalAllowed M w₁ w₂) I weight
    (tropicalAllowed_erase M w₁ w₂) (tropicalAllowed_of_independent M w₁ w₂ hnl hgen) ?_ ?_ ?_ he hj hT h
  · intro Q hQ
    have H := hQ
    unfold tagCover at H
    push Not at H
    obtain ⟨a,ht,hf⟩ := H
    have ht' : (true,a)∈Finset.univ\Q := by simp [ht]
    have hf' : (false,a)∈Finset.univ\Q := by simp [hf]
    have V := (stableMixedEuler_from_box M w₁ w₂ l u hcap Q (Finset.univ\Q)).trans
        (stableMixedEuler_zero_for_unlabelled M w₁ w₂ (hnl a) Q (Finset.univ\Q) ht' hf')
    refine Eq.trans ?_ V
    apply Finset.sum_congr rfl
    intro i _
    change (if tag i=Q then wt i else 0) =
      (if Q⊆tag i ∧ Disjoint (Finset.univ\Q) (tag i) then (1:ℚ) else 0)*wt i
    simp only [exact_tag_capture_condition]
    split <;> simp_all
  · intro U V hV
    let B := trueChoice U V
    have E := rawDemand_euler_exact M w₁ w₂ l u B
    have capE := hcap B
    change (rawDemand M w₁ w₂ l u B).Nonempty ↔ (globalRawDemand M w₁ w₂ B).Nonempty at capE
    change (if tropicalAllowed M w₁ w₂ U V then (1:ℚ) else 0) =
      ∑ Q : Finset (Bool×Fin (n+1)),weight Q*(if B⊆Q then 1 else 0)
    rw [←tag_weight_partition tag wt]
    simp only [tropicalAllowed,hV,true_and]
    calc
      _ = ∑ i : P,(if B⊆tag i then (1:ℚ) else 0)*wt i := by
        change (if (globalRawDemand M w₁ w₂ B).Nonempty then (1:ℚ) else 0) = _
        simpa only [capE] using E.symm
      _ = _ := Finset.sum_congr rfl (fun i _=>mul_comm _ _)
  · intro X
    have E := raw_coarsened_euler_independence M w₁ w₂ l u hnl hgen hcap X
    change (∑ Q : Finset (Bool×Fin (n+1)), weight Q*coarseTagProduct X Q) =
      ∑ U : Finset (Fin (n+1)), (if I U then 1 else 0)*faceKTerm X U
    rw [←tag_weight_partition tag wt]
    exact E

theorem tropical_fiberDifferenceMap_injective (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    {J S : Finset (Fin (n+1))} {e : Fin (n+1)} (he : e ∈ S) (hj : e ∉ J) :
    Function.Injective (fiberDifferenceMap (tropicalAllowed_erase M w₁ w₂) J S e) := by
  intro a b hab
  funext t
  obtain ⟨s,rfl⟩ := fiberForget_surjective_of_no_double (tropicalAllowed_erase M w₁ w₂) he hj
    (fun _ hT h => tropical_no_double_killed_fiber M w₁ w₂ hnl hgen he hj hT h) t
  exact congrFun hab s

theorem tropical_fiberDifference_cokernel (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i))
    {J S : Finset (Fin (n+1))} {e : Fin (n+1)} (he : e ∈ S) (hj : e ∉ J) :
    Function.Surjective (collapsePairs (fiberLift0 (F:=tropicalAllowed M w₁ w₂) he) (fiberLift1 he hj)) ∧
    (fiberDifferenceMap (tropicalAllowed_erase M w₁ w₂) J S e).range =
      (collapsePairs (fiberLift0 (F:=tropicalAllowed M w₁ w₂) he) (fiberLift1 he hj)).ker := by
  apply fiberDifference_cokernel (tropicalAllowed_erase M w₁ w₂) he hj
  exact fiberForget_surjective_of_no_double (tropicalAllowed_erase M w₁ w₂) he hj
    (fun _ hT h => tropical_no_double_killed_fiber M w₁ w₂ hnl hgen he hj hT h)

#print axioms tropical_fiberDifference_cokernel
#print axioms tropical_fiberDifferenceMap_injective
#print axioms tropical_no_double_killed_fiber
end KiwiLean.Speyer.Structure.Cells
