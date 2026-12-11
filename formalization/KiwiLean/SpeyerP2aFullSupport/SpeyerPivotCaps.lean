module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotMatroids

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

theorem centered_pivot_level (p : Fin (m+1)) (q : Fin (n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) {B B' : Set (Fin (m+1))}
    {C C' : Set (Fin (n+1))} (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C') :
    joinedLevel (pivotEval p) (pivotEval q)
        (intRealEmbed m (basisDiff M hB hB'), intRealEmbed n (basisDiff N hC hC')) =
      (bitVec B' p : ℝ)+(bitVec C' q : ℝ)-((bitVec B p : ℝ)+(bitVec C q : ℝ)) := by
  change ((bitVec B' p-bitVec B p : ℤ):ℝ)+((bitVec C' q-bitVec C q : ℤ):ℝ)=_
  push_cast
  ring

theorem centered_pivot_low_iff (p : Fin (m+1)) (q : Fin (n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) {B B' : Set (Fin (m+1))}
    {C C' : Set (Fin (n+1))} (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C') :
    joinedLevel (pivotEval p) (pivotEval q)
        (intRealEmbed m (basisDiff M hB hB'), intRealEmbed n (basisDiff N hC hC')) ≤
       1-(bitVec B p : ℝ)-(bitVec C q : ℝ) ↔ ¬(p∈B' ∧ q∈C') := by
  rw [centered_pivot_level p q M N hB hB' hC hC']
  by_cases a : p∈B' <;> by_cases b : q∈C' <;> simp [bitVec,a,b]
  all_goals linarith

theorem centered_pivot_high_iff (p : Fin (m+1)) (q : Fin (n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) {B B' : Set (Fin (m+1))}
    {C C' : Set (Fin (n+1))} (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C') :
    1-(bitVec B p : ℝ)-(bitVec C q : ℝ) ≤
      joinedLevel (pivotEval p) (pivotEval q)
        (intRealEmbed m (basisDiff M hB hB'), intRealEmbed n (basisDiff N hC hC')) ↔
      (p∈B' ∨ q∈C') := by
  rw [centered_pivot_level p q M N hB hB' hC hC']
  by_cases a : p∈B' <;> by_cases b : q∈C' <;> simp [bitVec,a,b] <;> linarith

theorem centered_pivot_middle_iff (p : Fin (m+1)) (q : Fin (n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) {B B' : Set (Fin (m+1))}
    {C C' : Set (Fin (n+1))} (hB : M.IsBase B) (hB' : M.IsBase B') (hC : N.IsBase C) (hC' : N.IsBase C') :
    joinedLevel (pivotEval p) (pivotEval q)
      (intRealEmbed m (basisDiff M hB hB'), intRealEmbed n (basisDiff N hC hC')) =
       1-(bitVec B p : ℝ)-(bitVec C q : ℝ) ↔ (p∈B' ∨ q∈C') ∧ ¬(p∈B' ∧ q∈C') := by
  rw [le_antisymm_iff,centered_pivot_low_iff p q M N hB hB' hC hC',
    centered_pivot_high_iff p q M N hB hB' hC hC',and_comm]

theorem series_pivot_cap (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) {B : Set (Fin (m+1))} {C : Set (Fin (n+1))}
    (hB : M.IsBase B) (hC : N.IsBase C) (h : ¬(p∈B ∧ q∈C)) :
    let D := gluedSeries M N hM hN p q r hp hq
    let F := pivotIndexLeft p r '' B ∪ pivotIndexRight q r '' C
    let hF : D.IsBase F := (gluedSeries_bases M N hM hN p q r hp hq F).mpr ⟨B,C,hB,hC,h,rfl⟩
    mergeRealLin p q r '' atMost (joinedLevel (pivotEval p) (pivotEval q))
      (1-(bitVec B p : ℝ)-(bitVec C q : ℝ)) (convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)) =
      convexHull ℝ (basisRays D hF) := by
  intro D F hF
  rw [centered_cut_atMost (pivotEval p) (pivotEval q) _ _ _ _
    (fun _ hx => bitVec_pivot_eval p M hB hx) (fun _ hx => bitVec_pivot_eval q N hC hx),
    LinearMap.image_convexHull]
  let K := {z | joinedLevel (pivotEval p) (pivotEval q) z ≤ 1-(bitVec B p : ℝ)-(bitVec C q : ℝ)}
  have H0 : bitVec F=mergedBits p q r 0 B C := pivot_series_bits p q r B C h
  change convexHull ℝ (mergeRealLin p q r '' ((basisRays M hB ×ˢ basisRays N hC)∩K)) = _
  rw [merge_projected_rays p q r 0 M N D hB hC hF H0 K]
  · intro B' C' hB' hC' H
    have H' := (centered_pivot_low_iff p q M N hB hB' hC hC').mp H
    refine ⟨_,(gluedSeries_bases M N hM hN p q r hp hq _).mpr ⟨B',C',hB',hC',H',rfl⟩,
      pivot_series_bits p q r B' C' H'⟩
  · intro F' H
    obtain ⟨B',C',hB',hC',H',rfl⟩ := (gluedSeries_bases M N hM hN p q r hp hq _).mp H
    exact ⟨B',C',hB',hC',(centered_pivot_low_iff p q M N hB hB' hC hC').mpr H',
      pivot_series_bits p q r B' C' H'⟩

theorem parallel_pivot_cap (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : M.IsNonloop p) (hq : N.IsNonloop q) {B : Set (Fin (m+1))} {C : Set (Fin (n+1))}
    (hB : M.IsBase B) (hC : N.IsBase C) (h : (p∈B ∨ q∈C)) :
    let D := gluedParallel M N hM hN p q r hp hq
    let F := parallelMerge r (pivotIndexLeft p r '' B) (pivotIndexRight q r '' C)
    let hF : D.IsBase F := (gluedParallel_bases M N hM hN p q r hp hq F).mpr ⟨B,C,hB,hC,h,rfl⟩
    mergeRealLin p q r '' atLeast (joinedLevel (pivotEval p) (pivotEval q))
      (1-(bitVec B p : ℝ)-(bitVec C q : ℝ)) (convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)) =
      convexHull ℝ (basisRays D hF) := by
  intro D F hF
  rw [centered_cut_atLeast (pivotEval p) (pivotEval q) _ _ _ _
    (fun _ hx => bitVec_pivot_eval p M hB hx) (fun _ hx => bitVec_pivot_eval q N hC hx),
    LinearMap.image_convexHull]
  let K := {z | joinedLevel (pivotEval p) (pivotEval q) z ≥ 1-(bitVec B p : ℝ)-(bitVec C q : ℝ)}
  have H0 : bitVec F=mergedBits p q r 1 B C := pivot_parallel_bits p q r B C h
  change convexHull ℝ (mergeRealLin p q r '' ((basisRays M hB ×ˢ basisRays N hC)∩K)) = _
  rw [merge_projected_rays p q r 1 M N D hB hC hF H0 K]
  · intro B' C' hB' hC' H
    have H' := (centered_pivot_high_iff p q M N hB hB' hC hC').mp H
    refine ⟨_,(gluedParallel_bases M N hM hN p q r hp hq _).mpr ⟨B',C',hB',hC',H',rfl⟩,
      pivot_parallel_bits p q r B' C' H'⟩
  · intro F' H
    obtain ⟨B',C',hB',hC',H',rfl⟩ := (gluedParallel_bases M N hM hN p q r hp hq _).mp H
    exact ⟨B',C',hB',hC',(centered_pivot_high_iff p q M N hB hB' hC hC').mpr H',
      pivot_parallel_bits p q r B' C' H'⟩

#print axioms parallel_pivot_cap
#print axioms series_pivot_cap
end KiwiLean.Speyer.Structure
