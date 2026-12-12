module

public import KiwiLean.SpeyerP2bcSupport.P2bRawBoxNoTagEuler
public import KiwiLean.SpeyerP2bcSupport.P2bStableRawDemand

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate Filter Set Matroid
open scoped Classical Topology BigOperators
variable {n : ℕ}

theorem stableMixedEuler_zero_for_unlabelled_zero (M : Matroid (Fin (n+1)))
    (w₁ w₂ : Fin (n+1)→ℝ) (hnl : M.IsNonloop 0)
    (F G : Finset (Bool×Fin (n+1))) (h₁ : (true,0)∈G) (h₂ : (false,0)∈G) :
    stableMixedEuler M w₁ w₂ F G=0 := by
  obtain ⟨R,hR,hcap⟩ := raw_capturing_cube_exists M w₁ w₂
  let W₁ := ∑ j : Fin n, |w₁ j.succ-w₁ 0|
  let W₂ := ∑ j : Fin n, |w₂ j.succ-w₂ 0|
  let u : Fin (n+1)→ℝ := Fin.cons (α:=fun _=>ℝ) (R+W₁+W₂) (fun _ : Fin n=>R)
  have hw₁ : 0 ≤ W₁ := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have hw₂ : 0 ≤ W₂ := Finset.sum_nonneg fun _ _=>abs_nonneg _
  have b₁ (i : Fin n) : w₁ i.succ-w₁ 0 ≤ W₁ := (le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i=>|w₁ i.succ-w₁ 0|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i))
  have b₂ (i : Fin n) : w₂ i.succ-w₂ 0 ≤ W₂ := (le_abs_self _).trans
    (Finset.single_le_sum (f:=fun i=>|w₂ i.succ-w₂ 0|) (fun _ _=>abs_nonneg _) (Finset.mem_univ i))
  have hu₁ (i : Fin n) : u i.succ+w₁ i.succ ≤ u 0+w₁ 0 := by change R+w₁ i.succ ≤ R+W₁+W₂+w₁ 0; linarith [b₁ i]
  have hu₂ (i : Fin n) : u i.succ+w₂ i.succ ≤ u 0+w₂ 0 := by change R+w₂ i.succ ≤ R+W₁+W₂+w₂ 0; linarith [b₂ i]
  have hcap' : rawCapturingBox M w₁ w₂ (fun _=>-R) u := by
    refine rawCapturingBox_mono M w₁ w₂ _ _ _ _ hcap (fun _=>le_rfl) ?_
    intro i
    cases i using Fin.cases with
    | zero => change R ≤ R+W₁+W₂; linarith
    | succ i => exact le_rfl
  exact (stableMixedEuler_from_box M w₁ w₂ _ _ hcap' F G).symm.trans
    (rawMixedDemand_euler_zero M w₁ w₂ _ _ hnl hu₁ hu₂ F G h₁ h₂)

#print axioms stableMixedEuler_zero_for_unlabelled_zero
end KiwiLean.Speyer.Structure.Cells
