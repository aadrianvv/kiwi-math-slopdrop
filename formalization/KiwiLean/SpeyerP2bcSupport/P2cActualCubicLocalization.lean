module

public import KiwiLean.SpeyerP2bcSupport.P2cActualCubicNumerator

@[expose] public section
namespace KiwiLean.Speyer
open Polynomial Set Matroid
open scoped Classical BigOperators Polynomial

theorem actual_cubic_order_localization {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (hn : 0 < L.length) (hnd : L.Nodup)
    (he : M.IsNonloop e) (hC : M.coloops = ∅)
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
      cubicNumerator B z (Fin.last L.length) d / adjacentDenom (V.insertIdx k.val w)) =
      quotientProduct D x * (basisFactor b x).coeff d * (filteredRoots b x q).coeff 2 / adjacentDenom V := by
  classical
  let V := List.ofFn x
  let q : Fin L.length := ⟨L.length-1,by omega⟩
  let b (i : Fin L.length) := rankJump (M ／ {e}) L i
  let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
  let A := (basisFactor b x).coeff d
  let Bprev := previousCoeff (basisFactor b x) d
  let P := quotientProduct D x
  let h := (filteredRoots D x q).coeff 2
  let v := (filteredRoots D x q).coeff 1
  let a (i : ℕ) := V.getD (i-1) 0
  have ha (i : ℕ) (hi : 0 < i) (hin : i ≤ L.length) : a i = x ⟨i-1,by omega⟩ :=
    coordinate_getD_ofFn _ _ (by omega)
  have hAn (i : ℕ) (hi : 0 < i) (hin : i ≤ L.length) : w ≠ a i := by
    intro H
    exact hw (by rw [H,ha _ hi hin]; exact List.mem_ofFn.mpr ⟨_,rfl⟩)
  obtain ⟨j,hj,hjl,hTrace,hN⟩ := actual_cubic_numerator M L hn hnd he hC hground x w d
  let p : Fin L.length := ⟨j-1,by omega⟩
  have ht : a j = x p := ha _ hj hjl
  have hq : a L.length = x q := ha _ hn le_rfl
  let Q (i : ℕ) := if i < j then a j*(A-w*Bprev)*(h + if j < L.length then a j*v else 0)
      else if i < L.length then w*(A-a j*Bprev)*(h+w*v)
      else w*(A-a j*Bprev)*(h + if j < L.length then a L.length*v else 0)
  have hSum :
      (∑ i ∈ Finset.range (L.length+1),
        insertionWeight L.length (fun z => 1/(w-a z)) i * Q i) =
      A * (h + if j < L.length then a j*v else 0) := by
    have HT := marked_one_order_sum hn hj hjl w A Bprev h v h a (hAn _ hj hjl) (hAn _ hn le_rfl)
    dsimp only at HT
    have hform : (if j < L.length then h+a j*v else h) =
        h + (if j < L.length then a j*v else 0) := by split <;> simp
    have hform' : (if j < L.length then h+a L.length*v else h) =
        h + (if j < L.length then a L.length*v else 0) := by split <;> simp
    simp only [hform,hform'] at HT
    exact HT
  have hNN (k : Fin (L.length+1)) :
      let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i
      let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
      cubicNumerator B z (Fin.last L.length) d = P*Q k.val := by
    simpa only [P,Q,h,v,A,Bprev,b,D,ht,hq] using hN k
  have hT : (filteredRoots b x q).coeff 2 = h + if j < L.length then a j*v else 0 := by
    rw [ht]
    exact hTrace
  dsimp only
  simp_rw [hNN]
  have hV : V.length = L.length := List.length_ofFn
  have hVnz := denom_ne_zero_of_nodup V hx
  calc
    _ = ∑ k : Fin (L.length+1), (P / adjacentDenom V) *
          (insertionWeight L.length (fun z => 1/(w-a z)) k.val * Q k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      have H := actual_denominator_ratio V (by rwa [hV]) hx w hw k.val (by rw [hV]; omega)
      rw [hV] at H
      change adjacentDenom V / adjacentDenom (V.insertIdx k.val w) = _ at H
      rw [← H]
      field_simp [hVnz]
      ring
    _ = _ := by
      rw [← Finset.mul_sum,Fin.sum_univ_eq_sum_range (fun i => insertionWeight L.length (fun z => 1/(w-a z)) i * Q i) (L.length+1),hSum,← hT]
      ring

#print axioms actual_cubic_order_localization
end KiwiLean.Speyer
