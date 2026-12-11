module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerAxisBi

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Classical Polynomial
variable {m n : ℕ}

theorem pivot_diagonal_split (p : Fin (m+1)) (q : Fin (n+1)) (r : Fin (m+n+1))
    (M : Matroid (Fin (m+1))) (N : Matroid (Fin (n+1))) (hM : M.E=univ) (hN : N.E=univ)
    (hp : ¬M.IsColoop p) (hq : ¬N.IsColoop q) (hn : M.IsNonloop p) (hnq : N.IsNonloop q)
    (T : Fin (m+n+1) → ℝˣ) (ht : Function.Injective T) (hr : T r=1)
    (hm : 1 ≤ m) (hn' : 1 ≤ n) (cM : cleanGround M) (cN : cleanGround N)
    (cS : cleanGround (gluedSeries M N hM hN p q r hp hq))
    (cP : cleanGround (gluedParallel M N hM hN p q r hn hnq))
    (cD : cleanGround (((gluedSeries M N hM hN p q r hp hq) ／ {r}).comap r.succAbove)) :
    let S := gluedSeries M N hM hN p q r hp hq
    let P := gluedParallel M N hM hN p q r hn hnq
    let D := (S ／ {r}).comap r.succAbove
    axisBi T S = axisBi (T ∘ r.succAbove) D ∧ axisBi T P = axisBi (T ∘ r.succAbove) D := by
  intro S P D
  let U := pivotTorusLeft p r T
  let V := pivotTorusRight q r T
  let W := T ∘ r.succAbove
  have hU := pivotTorusLeft_inj p r T ht
  have hV := pivotTorusRight_inj q r T ht
  have hW := ht.comp (Fin.succAbove_right_injective (p:=r))
  have gS := gluedSeries_ground M N hM hN p q r hp hq
  have gP := gluedParallel_ground M N hM hN p q r hn hnq
  have gD := chart_ground (S ／ {r}) r.succAbove (glued_contraction_ground p q r M N hM hN hp hq).symm
  have H : axisBi U M * axisBi V N =
      (1+vv)*axisBi T S + (1+uu)*axisBi T P - (1+vv)*(1+uu)*axisBi W D := by
    apply evalBi_ext
    intro u v
    simp only [map_mul,map_add,map_one,map_sub,evalBi_vv,evalBi_uu]
    rw [axisBi_eval (by omega) U hU M hM,axisBi_eval (by omega) V hV N hN,
      axisBi_eval (by omega) T ht S gS,axisBi_eval (by omega) T ht P gP,
      axisBi_eval (by omega) W hW D gD]
    exact pivot_global_split p q r M N hM hN hp hq hn hnq T ht (by omega) hr u v
  obtain ⟨L,R,_⟩ := diagonal_cut_cancel
    (diagonal_mul (axisBi_diagonal (by omega) U hU M hM cM) (axisBi_diagonal (by omega) V hV N hN cN))
    (axisBi_diagonal (by omega) T ht S gS cS) (axisBi_diagonal (by omega) T ht P gP cP)
    (axisBi_diagonal (by omega) W hW D gD cD) H
  exact ⟨L,R⟩

#print axioms pivot_diagonal_split
end KiwiLean.Speyer.Structure
