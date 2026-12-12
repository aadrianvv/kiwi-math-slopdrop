module

public import KiwiLean.SpeyerP2bcSupport.P2cActualCubicLocalization

@[expose] public section
namespace KiwiLean.Speyer
open Polynomial Set Matroid
open scoped Classical BigOperators Polynomial

noncomputable def lowerCubicNumerator {I : Type*} [Fintype I] [DecidableEq I]
    (b : I → Bool) (x : I → ℝ) (omitIndex : I) (d : ℕ) : ℝ :=
  quotientProduct b x * previousCoeff (basisFactor b x) d * (filteredRoots b x omitIndex).coeff 2

/-- The cubic deletion–contraction difference on one old traversal
equals the deletion-basis Chern coefficient times the contraction
quotient product and the first filtered quotient coefficient of the deletion. -/
theorem actual_cubic_order_difference {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (hn : 0 < L.length) (hnd : L.Nodup)
    (he : M.IsNonloop e) (hC : M.coloops = ∅)
    (hDC : (M ＼ {e}).coloops = ∅)
    (hground : {x | x ∈ L} = M.E \ {e})
    (x : Fin L.length → ℝ) (w : ℝ) (d : ℕ)
    (hx : (List.ofFn x).Nodup) (hw : w ∉ List.ofFn x) :
    let V := List.ofFn x
    let q : Fin L.length := ⟨L.length-1,by omega⟩
    let b (i : Fin L.length) := rankJump (M ／ {e}) L i
    let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
    (∑ k : Fin (L.length+1),
      let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i
      let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
      cubicNumerator B z (Fin.last L.length) d / adjacentDenom (V.insertIdx k.val w)) -
      cubicNumerator D x q d / adjacentDenom V -
      lowerCubicNumerator b x q d / adjacentDenom V =
      quotientProduct b x * (basisFactor D x).coeff d * (filteredRoots D x q).coeff 1 / adjacentDenom V := by
  classical
  let V := List.ofFn x
  let q : Fin L.length := ⟨L.length-1,by omega⟩
  let b (i : Fin L.length) := rankJump (M ／ {e}) L i
  let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
  have heC : ¬ M.IsColoop e := by
    intro H
    have H' : e ∈ M.coloops := H
    rw [hC] at H'
    exact H'
  obtain ⟨j,hj,hjl,hJ,hDj,_,_⟩ := actual_greedy_order_insertions M L he heC hground
  let p : Fin L.length := ⟨j-1,by omega⟩
  have hpval : p.val+1 = j := by dsimp [p]; omega
  have hqval : q.val+1 = L.length := by dsimp [q]; omega
  have hdb : D = addBasisAt b p := by
    funext i
    by_cases h : i = p
    · subst i
      simpa [D,p,addBasisAt] using hDj
    · have hJ' := hJ i.val i.isLt
      have H : i.val+1 ≠ j := by
        intro hh
        apply h
        apply Fin.ext
        omega
      have HB : (i.val+1 != j) = true := by simpa using H
      simpa [D,b,addBasisAt,h,HB] using hJ'.symm
  have hp : b p = false := by simpa [b,hpval] using hJ p.val p.isLt
  have hq : b q = false := contracted_last_is_quotient M L q.isLt hqval hnd hground hC
  have hDq : D q = false := by
    have hQ : {x | x ∈ L} = (M ＼ {e}).E := by rw [hground,Matroid.delete_ground]
    apply last_rankJump_false (M ＼ {e}) L q.isLt
      (last_prefix_is_complement L q.isLt hqval hnd hQ)
    · rw [← hQ]
      exact List.getElem_mem q.isLt
    · intro H
      have H' : L[q.val] ∈ (M ＼ {e}).coloops := H
      rw [hDC] at H'
      exact H'
  have hpq : p ≠ q := by
    intro H
    have hDP : D p = true := by rw [hdb]; simp [addBasisAt]
    rw [H,hDq] at hDP
    contradiction
  have htrace : (filteredRoots b x q).coeff 2 =
      (filteredRoots D x q).coeff 2 + x p*(filteredRoots D x q).coeff 1 := by
    have HH := deletion_filter_two b x p q hp
    rw [← hdb,ite_eq_right hpq] at HH
    exact HH
  have hprod : quotientProduct b x = x p * quotientProduct D x := by
    rw [hdb]
    exact quotientProduct_add b x p hp
  have hcoeff : (basisFactor D x).coeff d =
      (basisFactor b x).coeff d - x p * previousCoeff (basisFactor b x) d := by
    rw [hdb,basisFactor_add b x p hp,negRoot_coeff]
  have H := actual_cubic_order_localization M L hn hnd he hC hground x w d hx hw
  dsimp only at H ⊢
  rw [H]
  change quotientProduct D x * (basisFactor b x).coeff d * (filteredRoots b x q).coeff 2 /
      adjacentDenom V - cubicNumerator D x q d / adjacentDenom V -
      lowerCubicNumerator b x q d / adjacentDenom V =
      quotientProduct b x * (basisFactor D x).coeff d * (filteredRoots D x q).coeff 1 / adjacentDenom V
  rw [cubicNumerator,lowerCubicNumerator,htrace,hprod,hcoeff]
  ring

#print axioms actual_cubic_order_difference
end KiwiLean.Speyer
