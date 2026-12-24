module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerActualSeriesParallel

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open KiwiLean.Speyer.Structure Matroid Set Polynomial
open scoped Classical BigOperators Polynomial
variable {m n : ℕ}

theorem gluedH_product (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1)))
    (hM : M.E=univ) (hN : N.E=univ) (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (cM : cleanGround M) (cN : cleanGround N) (hm : 1≤ m) (hn : 1≤ n)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hNp : M.IsNonloop p) (hNq : N.IsNonloop q)
    (cS : cleanGround (gluedSeries M N hM hN p q r hp hq))
    (cP : cleanGround (gluedParallel M N hM hN p q r hNp hNq))
    (cD : cleanGround ((gluedSeries M N hM hN p q r hp hq) ／ {r})) :
    actualH M*actualH N=Polynomial.X*actualH (gluedSeries M N hM hN p q r hp hq) := by
  let S := gluedSeries M N hM hN p q r hp hq
  let P := gluedParallel M N hM hN p q r hNp hNq
  let D := S ／ {r}
  let T := pivotCharacter r
  let U := pivotTorusLeft p r T
  let V := pivotTorusRight q r T
  let W := T ∘ r.succAbove
  have ht := pivotCharacter_inj r
  have hu := pivotTorusLeft_inj p r T ht
  have hv := pivotTorusRight_inj q r T ht
  have hw := ht.comp (Fin.succAbove_right_injective (p:=r))
  have gS := gluedSeries_ground M N hM hN p q r hp hq
  have gP := gluedParallel_ground M N hM hN p q r hNp hNq
  have gD := glued_contraction_ground p q r M N hM hN hp hq
  have GD := chart_ground D r.succAbove gD.symm
  have J := pivot_actualH_identity p q r M N hM hN hp hq hNp hNq hm hn cM cN cS cP cD
  change actualH S=actualH D ∧ actualH P=actualH D at J
  apply Polynomial.funext
  intro t
  have H := pivot_global_split p q r M N hM hN hp hq hNp hNq T ht (by omega)
    (pivotCharacter_at r) (1-t) 1
  change axisSum U hu M hM (1-t) 1*axisSum V hv N hN (1-t) 1 =
    (1+1)*axisSum T ht S gS (1-t) 1+
      (1+(1-t))*axisSum T ht P gP (1-t) 1-
      (1+1)*(1+(1-t))*axisSum W hw (D.comap r.succAbove) GD (1-t) 1 at H
  rw [←axisBi_eval (by omega) U hu M hM,←axisBi_eval (by omega) V hv N hN,
    ←axisBi_eval (by omega) T ht S gS,←axisBi_eval (by omega) T ht P gP,
    ←axisBi_eval (by omega) W hw (D.comap r.succAbove) GD] at H
  rw [axisBi_eq_actualH (by omega) M hM cM U hu,axisBi_eq_actualH (by omega) N hN cN V hv,
    axisBi_eq_actualH (by omega) S gS cS T ht,axisBi_eq_actualH (by omega) P gP cP T ht,
    axisBi_eq_actualH_chart (by omega) D r.succAbove Fin.succAbove_right_injective gD.symm cD W hw,
    eval_pvToBi,eval_pvToBi,eval_pvToBi,eval_pvToBi,eval_pvToBi] at H
  simp only [mul_one,sub_sub_cancel,J.2,←J.1] at H
  change (actualH M * actualH N).eval t = (X * actualH S).eval t
  simpa only [eval_mul,eval_X] using H.trans (by ring)

#print axioms gluedH_product
end KiwiLean.Speyer.Structure.Cells
