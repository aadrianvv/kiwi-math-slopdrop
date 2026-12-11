module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotTransferBasis

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

theorem pivot_local_laurent (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) (hnq : N.IsNonloop q)
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))} (hB : M.IsBase B) (hC : N.IsBase C)
    (T : Fin (m+n+1) → ℝˣ) (ht : Function.Injective T) (v : ℝ)
    (mid : let A := convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)
           let L := joinedLevel (pivotEval p) (pivotEval q)
           let c := 1-(bitVec B p : ℝ)-(bitVec C q : ℝ)
           (p∈B ∨ q∈C) → ¬(p∈B ∧ q∈C) →
           ∃ W : EvalWitness etaLattice (mergedTorus p q r T)
             (tangentLattice (pivotEmbed m n) (onCut L c A) 0), W.value=v) :
    let U := pivotTorusLeft p r T
    let V := pivotTorusRight q r T
    let F := pivotIndexLeft p r '' B
    let G := pivotIndexRight q r '' C
    let S := gluedSeries M N hM hN p q r hp hq
    let P := gluedParallel M N hM hN p q r hn hnq
    let s := basisHilbert (torusScalar T) (torusScalar_root_ne T ht) S
       (gluedSeries_ground M N hM hN p q r hp hq) (F ∪ G)
    let t := basisHilbert (torusScalar T) (torusScalar_root_ne T ht) P
       (gluedParallel_ground M N hM hN p q r hn hnq) (parallelMerge r F G)
    basisHilbert (torusScalar U) (torusScalar_root_ne U (pivotTorusLeft_inj p r T ht)) M hM B *
    basisHilbert (torusScalar V) (torusScalar_root_ne V (pivotTorusRight_inj q r T ht)) N hN C =
      (if ¬(p∈B ∧ q∈C) then s else 0) + (if p∈B ∨ q∈C then t else 0) -
        (if (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C) then v else 0) := by
  intro U V F G S P s t
  let A := convexHull ℝ (basisRays M hB) ×ˢ convexHull ℝ (basisRays N hC)
  let L := joinedLevel (pivotEval p) (pivotEval q)
  let c : ℝ := 1-(bitVec B p : ℝ)-(bitVec C q : ℝ)
  let φ := mergedTorus p q r T
  have hc : Convex ℝ A := (convex_convexHull ℝ _).prod (convex_convexHull ℝ _)
  obtain ⟨W,hW⟩ := pivot_product_witness p q r M N hM hN hB hC T ht
  have hl : ∃ X : EvalWitness etaLattice φ (tangentLattice (pivotEmbed m n) (atMost L c A) 0),
      X.value = (if ¬(p∈B ∧ q∈C) then s else 0) := by
    by_cases H : ¬(p∈B ∧ q∈C)
    · rw [ite_eq_left H]
      have hF := (gluedSeries_bases M N hM hN p q r hp hq (F ∪ G)).mpr ⟨B,C,hB,hC,H,rfl⟩
      exact pivot_transfer_basis_value p q r T ht _ S _ hF (series_pivot_cap p q r M N hM hN hp hq hB hC H)
    · rw [ite_eq_right H]
      obtain ⟨hb,hc'⟩ := not_not.mp H
      apply pivot_transfer_zero_value
      intro hx
      have hh : L 0 ≤ c := hx.2
      norm_num [c,bitVec,hb,hc'] at hh
  have hr : ∃ X : EvalWitness etaLattice φ (tangentLattice (pivotEmbed m n) (atLeast L c A) 0),
      X.value = (if p∈B ∨ q∈C then t else 0) := by
    by_cases H : p∈B ∨ q∈C
    · rw [ite_eq_left H]
      have hF := (gluedParallel_bases M N hM hN p q r hn hnq (parallelMerge r F G)).mpr ⟨B,C,hB,hC,H,rfl⟩
      exact pivot_transfer_basis_value p q r T ht _ P _ hF (parallel_pivot_cap p q r M N hM hN hn hnq hB hC H)
    · rw [ite_eq_right H]
      obtain ⟨hb,hc'⟩ := not_or.mp H
      apply pivot_transfer_zero_value
      intro hx
      have hh : c ≤ L 0 := hx.2
      norm_num [c,bitVec,hb,hc'] at hh
  have hm : ∃ X : EvalWitness etaLattice φ (tangentLattice (pivotEmbed m n) (onCut L c A) 0),
      X.value = (if (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C) then v else 0) := by
    by_cases H : (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C)
    · rw [ite_eq_left H]
      exact mid H.1 H.2
    · rw [ite_eq_right H]
      apply pivot_transfer_zero_value
      intro hx
      have hh : L 0 = c := hx.2
      by_cases hb : p∈B <;> by_cases hc' : q∈C <;> simp_all [c,bitVec]
  obtain ⟨X,hX⟩ := hl
  obtain ⟨Y,hY⟩ := hr
  obtain ⟨Z,hZ⟩ := hm
  rw [←hW,←hX,←hY,←hZ]
  exact tangentLaurentCut (pivotEmbed m n) φ L c A hc 0 W X Y Z

#print axioms pivot_local_laurent
end KiwiLean.Speyer.Structure
