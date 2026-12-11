module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotCaps
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTwoSum

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

theorem middle_pivot_cap (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p)
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))}
    (hB : M.IsBase B) (hC : N.IsBase C) (h : (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C)) :
    let D := (gluedSeries M N hM hN p q r hp hq) ／ {r}
    let F := (pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C) \ {r}
    let hF : D.IsBase F := (gluedTwoSum_bases M N hM hN p q r hp hq hn F).mpr ⟨B,C,hB,hC,h.1,h.2,rfl⟩
    mergeRealLin p q r '' onCut (joinedLevel (pivotEval p) (pivotEval q))
      (1-(bitVec B p : ℝ)-(bitVec C q : ℝ)) (convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)) =
      convexHull ℝ (basisRays D hF) := by
  intro D F hF
  rw [centered_cut_onCut (pivotEval p) (pivotEval q) _ _ _ _
    (fun _ hx => bitVec_pivot_eval p M hB hx) (fun _ hx => bitVec_pivot_eval q N hC hx),
    LinearMap.image_convexHull]
  let K := {z | joinedLevel (pivotEval p) (pivotEval q) z = 1-(bitVec B p : ℝ)-(bitVec C q : ℝ)}
  have H0 : bitVec F=mergedBits p q r 1 B C := pivot_twoSum_bits p q r B C h
  change convexHull ℝ (mergeRealLin p q r '' ((basisRays M hB ×ˢ basisRays N hC)∩K)) = _
  rw [merge_projected_rays p q r 1 M N D hB hC hF H0 K]
  · intro B' C' hB' hC' H
    have H' := (centered_pivot_middle_iff p q M N hB hB' hC hC').mp H
    refine ⟨_,(gluedTwoSum_bases M N hM hN p q r hp hq hn _).mpr ⟨B',C',hB',hC',H'.1,H'.2,rfl⟩,
      pivot_twoSum_bits p q r B' C' H'⟩
  · intro F' H
    obtain ⟨B',C',hB',hC',H₁,H₂,rfl⟩ := (gluedTwoSum_bases M N hM hN p q r hp hq hn _).mp H
    exact ⟨B',C',hB',hC',(centered_pivot_middle_iff p q M N hB hB' hC hC').mpr ⟨H₁,H₂⟩,
      pivot_twoSum_bits p q r B' C' ⟨H₁,H₂⟩⟩

#print axioms middle_pivot_cap
end KiwiLean.Speyer.Structure
