import KiwiLean.Nill.Wave1_1EulerIntervals
import KiwiLean.Nill.Wave1_1ToricAbstract

open Set
namespace KiwiLean.Wave1_1

variable {E I : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def exposedFaceSet (P : Set E) : Set (Set E) := {F | IsExposed ℝ P F}

omit [FiniteDimensional ℝ E] in
theorem exposedFaceSet_finite {S : Set E} (hS : S.Finite) :
    (exposedFaceSet (convexHull ℝ S)).Finite := by
  apply (polytopeExposedFaces_finite hS).subset
  intro F hF
  obtain h | hn := F.eq_empty_or_nonempty
  · exact Or.inl h
  obtain ⟨f,b,hf,he⟩ := exposed_normal_form hF hn
  exact Or.inr ⟨f.toLinearMap,b,fun x hx => hf x (subset_convexHull ℝ _ hx),he⟩

theorem exposedFaceRank_strict {P F G : Set E} (hF : IsExposed ℝ P F) (hG : IsExposed ℝ P G)
    (hFG : F ⊂ G) : exposedFaceRank F < exposedFaceRank G := by
  classical
  have hsub := (ssubset_iff_subset_ne.mp hFG).1
  have hne := (ssubset_iff_subset_ne.mp hFG).2
  obtain rfl | hn := F.eq_empty_or_nonempty
  · have hG' : G.Nonempty := by obtain ⟨x,hx,_⟩ := (ssubset_iff_exists.mp hFG).2; exact ⟨x,hx⟩
    simp [exposedFaceRank,hG']
  · simp only [exposedFaceRank,ite_eq_left hn,ite_eq_left (hn.mono hsub)]
    exact Nat.add_lt_add_right (exposed_face_dimension_lt (hF.mono hG.subset hsub) hn hne) 1

theorem exposedFaceRank_le_top {P F : Set E} (hF : IsExposed ℝ P F) :
    exposedFaceRank F ≤ exposedFaceRank P := by
  by_cases h : F=P
  · rw [h]
  · exact (exposedFaceRank_strict hF (IsExposed.refl _) (ssubset_iff_subset_ne.mpr ⟨hF.subset,h⟩)).le

noncomputable def dualFaceRank (P : Set E) (F : exposedFaceSet P) : ℕ :=
  exposedFaceRank P - exposedFaceRank (F : Set E)

omit [FiniteDimensional ℝ E] in
noncomputable def dualFaceBelow (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) : Finset (exposedFaceSet P) :=
  open Classical in Finset.univ.filter (fun G => (F : Set E) ⊂ (G : Set E))

theorem dualFaceRank_drop (P : Set E) [Fintype (exposedFaceSet P)]
    (F G : exposedFaceSet P) (h : G ∈ dualFaceBelow P F) : dualFaceRank P G < dualFaceRank P F := by
  classical
  have hs : (F : Set E) ⊂ (G : Set E) := (Finset.mem_filter.mp h).2
  have ha := exposedFaceRank_strict F.property G.property hs
  have hb := exposedFaceRank_le_top G.property
  unfold dualFaceRank
  omega

/-- Toric g of the dual of the actual face interval [F,P], defined by
the low-degree projection of the defining recurrence. -/
noncomputable def actualDualToricCoeff (P : Set E) [Fintype (exposedFaceSet P)]
    (F : exposedFaceSet P) (j : ℕ) : ℝ :=
  KiwiLean.Wave1_1Toric.toricCoeff (dualFaceRank P) (dualFaceBelow P) (dualFaceRank_drop P) F j

theorem actualDualToricCoeff_zero [Fintype I]
    (l : I → E →ₗ[ℝ] ℝ) (b : I → ℝ)
    (hbounded : ∃ R : ℝ, ∀ y ∈ halfspacePolytope l b, ‖y‖ ≤ R)
    [Fintype (exposedFaceSet (halfspacePolytope l b))]
    (F : exposedFaceSet (halfspacePolytope l b)) :
    actualDualToricCoeff (halfspacePolytope l b) F 0 = 1 := by
  classical
  let P := halfspacePolytope l b
  unfold actualDualToricCoeff
  apply KiwiLean.Wave1_1Toric.toricCoeff_zero_of_eulerian
  intro A ha
  have hAN : (A:Set E) ≠ P := by
    intro h
    have H : dualFaceRank P A = 0 := by unfold dualFaceRank; rw [h,Nat.sub_self]
    exact (Nat.ne_of_gt ha) H
  have hAP : (A:Set E) ⊂ P := ssubset_iff_subset_ne.mpr ⟨A.property.subset,hAN⟩
  have HE := polytope_face_interval_euler l b hbounded (IsExposed.refl P) A.property hAP
  let T := dualFaceBelow P A
  let B := intervalAbove P (A:Set E)
  let e : T ≃ B :=
    { toFun := fun a => ⟨a.val.val,a.val.property,(Finset.mem_filter.mp a.property).2⟩
      invFun := fun a => ⟨⟨a.val,a.property.1⟩,Finset.mem_filter.mpr ⟨Finset.mem_univ _,a.property.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }
  have : Fintype B := Fintype.ofEquiv T e
  rw [finsum_eq_sum_of_fintype,← Fintype.sum_equiv e
    (fun a : T => sweepWeight (exposedFaceRank a.val.val - exposedFaceRank (A:Set E) - 1))
    (fun a : B => sweepWeight (exposedFaceRank a.val - exposedFaceRank (A:Set E) - 1))
    (fun _ => rfl)] at HE
  change ∑ y ∈ T, (-1 : ℝ) ^ (dualFaceRank P A - dualFaceRank P y) = -1
  rw [← Finset.sum_attach]
  have HI (G : T) : (sweepWeight (exposedFaceRank G.val.val - exposedFaceRank (A:Set E) - 1) : ℝ) *
      (-1) = (-1 : ℝ) ^ (dualFaceRank P A - dualFaceRank P G.val) := by
    have hS := dualFaceRank_drop P A G.val G.property
    have hA := exposedFaceRank_le_top A.property
    have hG := exposedFaceRank_le_top G.val.property
    unfold dualFaceRank at hS ⊢
    rw [show exposedFaceRank P - exposedFaceRank (A:Set E) -
      (exposedFaceRank P - exposedFaceRank G.val.val) =
      exposedFaceRank G.val.val - exposedFaceRank (A:Set E) - 1 + 1 by omega]
    simp [sweepWeight,pow_succ]
  have Hreal := congrArg (fun z : ℤ => (z:ℝ)) HE
  push_cast at Hreal
  change (∑ G : T, (-1 : ℝ) ^ (dualFaceRank P A - dualFaceRank P G.val)) = -1
  calc
    _ = ∑ G : T, (sweepWeight (exposedFaceRank G.val.val - exposedFaceRank (A:Set E) - 1) : ℝ) * (-1) := by
      exact Finset.sum_congr rfl (fun x _ => (HI x).symm)
    _ = -1 := by rw [← Finset.sum_mul,Hreal,one_mul]

#print axioms actualDualToricCoeff_zero
end KiwiLean.Wave1_1
