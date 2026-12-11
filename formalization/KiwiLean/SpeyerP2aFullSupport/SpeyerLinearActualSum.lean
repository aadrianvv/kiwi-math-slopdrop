module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearActual

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem actual_linear_insertion_sum {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (hn : 0 < L.length)
    (he : M.IsNonloop e) (hC : ¬M.IsColoop e)
    (hground : {x | x∈L} = M.E \ {e}) (x : Fin L.length → ℝ) (w : ℝ) (d : ℕ)
    (hx : (List.ofFn x).Nodup) (hw : w∉List.ofFn x) :
    let V := List.ofFn x
    let b (i : Fin L.length) := rankJump (M ／ {e}) L i
    let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
    (∑ k : Fin (L.length+1), linearNumerator
       (fun (i : Fin (L.length+1)) => rankJump M (L.insertIdx k.val e) i.val)
       (@Fin.insertNth L.length (fun _ => ℝ) k w x) d / adjacentDenom (V.insertIdx k.val w)) =
       linearNumerator D x d / adjacentDenom V +
       quotientProduct b x * previousCoeff (basisFactor b x) d / adjacentDenom V := by
  intro V b D
  obtain ⟨j,hj,hjl,hD,hp,hN⟩ := actual_linear_insertion_terms M L hn he hC hground x w d
  let p : Fin L.length := ⟨j-1,by omega⟩
  let A := (basisFactor b x).coeff d
  let Bprev := previousCoeff (basisFactor b x) d
  let P := quotientProduct D x
  let a (i : ℕ) := V.getD (i-1) 0
  have ht : a j = x p := coordinate_getD_ofFn _ _ (by omega)
  have ht' : w ≠ a j := fun H => hw (by rw [H,ht]; exact List.mem_ofFn.mpr ⟨p,rfl⟩)
  let W (i : ℕ) := if i<j then a j*(A-w*Bprev) else w*(A-a j*Bprev)
  have hSum := linear_marked_sum hn hj hjl w A Bprev a ht'
  change (∑ i∈Finset.range (L.length+1), insertionWeight L.length (fun z => 1/(w-a z)) i * W i) = A at hSum
  have hV : V.length = L.length := List.length_ofFn
  have hVnz := denom_ne_zero_of_nodup V hx
  calc
    _ = ∑ k : Fin (L.length+1), (P / adjacentDenom V) *
          (insertionWeight L.length (fun z => 1/(w-a z)) k.val * W k.val) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [hN k]
      have E := actual_denominator_ratio V (by rwa [hV]) hx w hw k.val (by rw [hV]; omega)
      rw [hV] at E
      change adjacentDenom V / adjacentDenom (V.insertIdx k.val w) = _ at E
      rw [←E]
      change (P * (if k.val<j then x p*(A-w*Bprev) else w*(A-x p*Bprev))) /
        adjacentDenom (V.insertIdx k.val w) = _
      simp only [W,ht]
      field_simp [hVnz]
    _ = P*A / adjacentDenom V := by
      rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range
        (fun i => insertionWeight L.length (fun z => 1/(w-a z)) i * W i) (L.length+1),hSum]
      ring
    _ = _ := by
      change P*A / adjacentDenom V = P*(basisFactor D x).coeff d / adjacentDenom V +
         quotientProduct b x * Bprev / adjacentDenom V
      have hDb : D=addBasisAt b p := hD
      have hpb : b p=false := hp
      rw [show (basisFactor D x).coeff d = A - x p*Bprev by
        rw [hDb,basisFactor_add b x p hpb,negRoot_coeff]]
      rw [show quotientProduct b x = x p*P by rw [quotientProduct_add b x p hpb,←hDb]]
      ring

#print axioms actual_linear_insertion_sum
end KiwiLean.Speyer.Structure
