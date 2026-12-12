module

public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignTropical
public import KiwiLean.SpeyerP2bcSupport.P2bFiniteSignJoin

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators

theorem chart_coloring_count {n : ℕ} (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) (S : Finset (Fin (n+1))) :
    fiberCount (tropicalAllowed M w₁ w₂) ∅ S =
      ∑ T ∈ S.powerset, if (diagonalDilworth M (fun i _=>hnl i)).Indep (T : Set (Fin (n+1))) then 1 else 0 := by
  obtain ⟨R,_,hcap⟩ := raw_capturing_cube_exists M w₁ w₂
  let l : Fin (n+1) → ℝ := fun _=>-R
  let u : Fin (n+1) → ℝ := fun _=>R
  let P := RawTropicalProfiles w₁ w₂ l u
  let : Fintype P := Fintype.ofFinite P
  let tag := rawChartTag M w₁ w₂ l u
  let wt := rawChartWeight w₁ w₂ l u
  let weight (Q : Finset (Bool × Fin (n+1))) : ℚ := ∑ i : P, if tag i=Q then wt i else 0
  let I (Q : Finset (Fin (n+1))) := (diagonalDilworth M (fun i _=>hnl i)).Indep (Q : Set (Fin (n+1)))
  refine fiberCount_empty_eq_independent_subsets (tropicalAllowed M w₁ w₂) I weight
    ?_ ?_ ?_ S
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

theorem chart_coloring_count_card {n : ℕ} (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : ∀ i,M.IsNonloop i)
    (hgen : LinearIndependent ℚ (fun i=>w₁ i-w₂ i)) (S : Finset (Fin (n+1))) :
    (permitted S (tropicalAllowed M w₁ w₂ S)).card =
      (permitted S (fun T => (diagonalDilworth M (fun i _=>hnl i)).Indep (T : Set (Fin (n+1))))).card := by
  have H := (fiberCount_empty_eq_choices (tropicalAllowed M w₁ w₂) S).symm.trans
    (chart_coloring_count M w₁ w₂ hnl hgen S)
  simp only [←Finset.sum_filter] at H
  exact_mod_cast (by simpa only [Finset.sum_const, nsmul_eq_mul, mul_one,permitted] using H :
    ((permitted S (tropicalAllowed M w₁ w₂ S)).card : ℤ) =
      ((permitted S (fun T => (diagonalDilworth M (fun i _=>hnl i)).Indep (T : Set (Fin (n+1))))).card : ℤ))

#print axioms chart_coloring_count_card
end KiwiLean.Speyer.Structure.Cells
