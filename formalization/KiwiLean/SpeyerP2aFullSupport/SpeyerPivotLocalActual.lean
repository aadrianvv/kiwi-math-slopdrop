module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotLocal
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotMidValue

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped Classical
variable {m n : ℕ}

theorem glued_contraction_ground (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) :
    ((gluedSeries M N hM hN p q r hp hq) ／ {r}).E = range r.succAbove := by
  rw [contract_ground, gluedSeries_ground M N hM hN p q r hp hq]
  ext i
  simp only [mem_sdiff,mem_univ,true_and,mem_singleton_iff,mem_range]
  exact ⟨Fin.exists_succAbove_eq,fun ⟨j,h⟩ => h ▸ Fin.succAbove_ne r j⟩

theorem pivot_local_laurent_actual (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) (hnq : N.IsNonloop q)
    {B : Set (Fin (m+1))} {C : Set (Fin (n+1))} (hB : M.IsBase B) (hC : N.IsBase C)
    (T : Fin (m+n+1) → ℝˣ) (ht : Function.Injective T) (hk : m+n ≠ 0) :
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
    let D := S ／ {r}
    let H := glued_contraction_ground p q r M N hM hN hp hq
    let v := basisHilbertFin (T ∘ r.succAbove) (ht.comp Fin.succAbove_right_injective)
       (D.comap r.succAbove) (chart_ground D r.succAbove H.symm)
       (r.succAbove ⁻¹' ((F ∪ G) \ {r}))
    basisHilbert (torusScalar U) (torusScalar_root_ne U (pivotTorusLeft_inj p r T ht)) M hM B *
    basisHilbert (torusScalar V) (torusScalar_root_ne V (pivotTorusRight_inj q r T ht)) N hN C =
      (if ¬(p∈B ∧ q∈C) then s else 0) + (if p∈B ∨ q∈C then t else 0) -
        (if (p∈B ∨ q∈C) ∧ ¬(p∈B ∧ q∈C) then v else 0) := by
  intro U V F G S P s t D H v
  apply pivot_local_laurent p q r M N hM hN hp hq hn hnq hB hC T ht v
  intro A L c h₁ h₂
  have hb : D.IsBase ((F ∪ G) \ {r}) :=
    (gluedTwoSum_bases M N hM hN p q r hp hq hn _).mpr ⟨B,C,hB,hC,h₁,h₂,rfl⟩
  obtain ⟨X,hX⟩ := zeroPivot_tangent_value hk D r H hb T ht
  have G₀ := middle_pivot_cap p q r M N hM hN hp hq hn hB hC ⟨h₁,h₂⟩
  let J := congrArg (fun Z => tangentLattice (fun x => rootEmbed (m+n) (Additive.ofMul x)) Z 0) G₀.symm
  obtain ⟨Y,hY⟩ := pivot_transfer_witness p q r T (onCut L c A) (X.congr J)
  exact ⟨Y,hY.trans ((EvalWitness.value_congr X J).trans hX)⟩

#print axioms pivot_local_laurent_actual
end KiwiLean.Speyer.Structure
