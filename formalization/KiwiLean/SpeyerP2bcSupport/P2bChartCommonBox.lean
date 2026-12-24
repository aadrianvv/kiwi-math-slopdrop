module

public import KiwiLean.SpeyerP2bcSupport.P2bChartPolynomial
public import Mathlib.LinearAlgebra.Complex.FiniteDimensional

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure.Penultimate KiwiLean.Speyer.Structure Matroid Set
open scoped Classical BigOperators

theorem chart_common_box {n : ℕ} (M : Matroid (Fin (n+1))) (w₁ w₂ : Fin (n+1)→ℝ) :
    ∃ R : ℝ, CapturesShiftedFaces w₁ w₂ (fun _=>-R) (fun _=>R) ∧
      rawCapturingBox M w₁ w₂ (fun _=>-R) (fun _=>R) := by
  obtain ⟨R,_,h⟩ := some_box_captures_shifted_faces w₁ w₂
  obtain ⟨S,_,k⟩ := raw_capturing_cube_exists M w₁ w₂
  refine ⟨max R S,?_,rawCapturingBox_mono M w₁ w₂ _ _ _ _ k
    (fun _=>neg_le_neg (le_max_right _ _)) (fun _=>le_max_right _ _)⟩
  intro a b J hn
  obtain ⟨p,hp,hbox⟩ := h a b J hn
  refine ⟨p,hp,?_⟩
  intro i hi
  exact ⟨(neg_le_neg (le_max_left R S)).trans (hbox i hi).1,
    (hbox i hi).2.trans (le_max_left R S)⟩

theorem chart_generic_shifts (n : ℕ) :
    ∃ w₁ w₂ : Fin n→ℝ, LinearIndependent ℚ (w₂-w₁) ∧
      LinearIndependent ℚ (fun i=> w₁ i-w₂ i) := by
  obtain ⟨w, hw⟩ := exists_linearIndependent_of_le_rank
    (R:=ℚ) (M:=ℝ) (n:=n) (by rw [Real.rank_rat_real]; exact le_trans (Cardinal.natCast_le_aleph0) Cardinal.aleph0_le_continuum)
  refine ⟨0,w,by simpa only [sub_zero] using hw,?_⟩
  have K : (fun i => (0 : Fin n→ℝ) i-w i) = fun i=> -w i := by
    funext i; simp
  rw [K]
  exact hw.neg

theorem chart_rank_corank {n : ℕ} (M : Matroid (Fin n)) (hg : M.E=univ) :
    M.eRank.toNat+M✶.eRank.toNat=n := by
  have h := congrArg ENat.toNat M.eRank_add_eRank_dual
  have hM : M.eRank ≠ ⊤ := by rw [eRank_def]; exact finite_eRk _ _
  have hD : M✶.eRank ≠ ⊤ := by rw [eRank_def]; exact finite_eRk _ _
  rw [ENat.toNat_add hM hD,hg,Set.encard_univ] at h
  simpa using h

#print axioms chart_common_box
#print axioms chart_generic_shifts
end KiwiLean.Speyer.Structure.Cells
