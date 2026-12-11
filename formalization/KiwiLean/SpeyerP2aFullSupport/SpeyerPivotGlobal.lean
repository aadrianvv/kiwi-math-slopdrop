module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotSumReindex
public import KiwiLean.SpeyerP2aFullSupport.SpeyerPivotPairWeight

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Classical
variable {m n : ℕ}

noncomputable def axisSum {k : ℕ} (T : Fin k → ℝˣ) (ht : Function.Injective T)
    (M : Matroid (Fin k)) (hM : M.E=univ) (u v : ℝ) : ℝ :=
  ∑ B : BasesOn M, allAxisWeight T u v B.val * basisHilbertFin T ht M hM B.val

set_option maxHeartbeats 800000 in
theorem pivot_global_split (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) (hnq : N.IsNonloop q)
    (T : Fin (m+n+1) → ℝˣ) (ht : Function.Injective T) (hk : m+n ≠ 0) (hr : T r=1)
    (u v : ℝ) :
    let U := pivotTorusLeft p r T
    let V := pivotTorusRight q r T
    let S := gluedSeries M N hM hN p q r hp hq
    let P := gluedParallel M N hM hN p q r hn hnq
    let D := S ／ {r}
    let H := glued_contraction_ground p q r M N hM hN hp hq
    let hc := chart_ground D r.succAbove H.symm
    axisSum U (pivotTorusLeft_inj p r T ht) M hM u v *
    axisSum V (pivotTorusRight_inj q r T ht) N hN u v =
      (1+v)*axisSum T ht S (gluedSeries_ground M N hM hN p q r hp hq) u v +
      (1+u)*axisSum T ht P (gluedParallel_ground M N hM hN p q r hn hnq) u v -
      (1+v)*(1+u)*axisSum (T ∘ r.succAbove) (ht.comp Fin.succAbove_right_injective)
        (D.comap r.succAbove) hc u v := by
  intro U V S P D H hc
  let I := BasesOn M × BasesOn N
  let A (i : I) := pivotIndexLeft p r '' i.1.val
  let B (i : I) := pivotIndexRight q r '' i.2.val
  let SL (i : I) : Prop := ¬(p∈i.1.val ∧ q∈i.2.val)
  let SR (i : I) : Prop := p∈i.1.val ∨ q∈i.2.val
  let SM (i : I) : Prop := SR i ∧ SL i
  let sl (i : I) := A i ∪ B i
  let sr (i : I) := parallelMerge r (A i) (B i)
  let sm (i : I) := sl i \ {r}
  let gs (F : Set (Fin (m+n+1))) := allAxisWeight T u v F *
    basisHilbertFin T ht S (gluedSeries_ground M N hM hN p q r hp hq) F
  let gp (F : Set (Fin (m+n+1))) := allAxisWeight T u v F *
    basisHilbertFin T ht P (gluedParallel_ground M N hM hN p q r hn hnq) F
  let gd (F : Set (Fin (m+n))) := allAxisWeight (T ∘ r.succAbove) u v F *
    basisHilbertFin (T ∘ r.succAbove) (ht.comp Fin.succAbove_right_injective) (D.comap r.succAbove) hc F
  have ES : (∑ i : I, if SL i then gs (sl i) else 0) = ∑ F : BasesOn S, gs F.val :=
    sum_filter_equiv SL (series_bases_equiv p q r M N hM hN hp hq) _ _ (fun _ => rfl)
  have EP : (∑ i : I, if SR i then gp (sr i) else 0) = ∑ F : BasesOn P, gp F.val :=
    sum_filter_equiv SR (parallel_bases_equiv p q r M N hM hN hn hnq) _ _ (fun _ => rfl)
  let e := (middle_bases_equiv p q r M N hM hN hp hq hn).trans
    (chart_base_equiv D r.succAbove Fin.succAbove_right_injective H).symm
  have ED : (∑ i : I, if SM i then gd (r.succAbove ⁻¹' sm i) else 0) = ∑ F : BasesOn (D.comap r.succAbove), gd F.val := by
    apply sum_filter_equiv SM e
    intro w
    change gd (r.succAbove ⁻¹' sm w.val) = gd ((chart_base_equiv D r.succAbove Fin.succAbove_right_injective H).symm
      (middle_bases_equiv p q r M N hM hN hp hq hn w)).val
    rw [chart_base_equiv_symm_val]
    rfl
  change _ = (1+v)*(∑ F : BasesOn S, gs F.val) + (1+u)*(∑ F : BasesOn P, gp F.val) -
    (1+v)*(1+u)*(∑ F : BasesOn (D.comap r.succAbove), gd F.val)
  rw [←ES,←EP,←ED]
  simp only [axisSum, Finset.mul_sum, Finset.sum_mul, ←Finset.sum_add_distrib, ←Finset.sum_sub_distrib]
  rw [←Fintype.sum_prod_type_right']
  apply Finset.sum_congr rfl
  intro i _
  let a := basisHilbertFin U (pivotTorusLeft_inj p r T ht) M hM i.1.val
  let b := basisHilbertFin V (pivotTorusRight_inj q r T ht) N hN i.2.val
  let l := basisHilbertFin T ht S (gluedSeries_ground M N hM hN p q r hp hq) (sl i)
  let t := basisHilbertFin T ht P (gluedParallel_ground M N hM hN p q r hn hnq) (sr i)
  let d := basisHilbertFin (T ∘ r.succAbove) (ht.comp Fin.succAbove_right_injective) (D.comap r.succAbove) hc
    (r.succAbove ⁻¹' sm i)
  have E := pivot_local_laurent_actual p q r M N hM hN hp hq hn hnq i.1.property i.2.property T ht hk
  have K := weighted_actual_pivot_pair p q r T hr u v (a*b) l t d i.1.val i.2.val E
  change (allAxisWeight U u v i.1.val*a) * (allAxisWeight V u v i.2.val*b) = _
  rw [show (allAxisWeight U u v i.1.val*a) * (allAxisWeight V u v i.2.val*b) =
    allAxisWeight U u v i.1.val * allAxisWeight V u v i.2.val * (a*b) by ring]
  exact K

#print axioms pivot_global_split
end KiwiLean.Speyer.Structure
