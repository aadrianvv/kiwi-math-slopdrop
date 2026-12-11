module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearDeletion

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem actual_linear_insertion_terms {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (_hn : 0 < L.length)
    (he : M.IsNonloop e) (hC : ¬M.IsColoop e)
    (hground : {x | x∈L} = M.E \ {e}) (x : Fin L.length → ℝ) (w : ℝ) (d : ℕ) :
    ∃ j, ∃ hj : 0<j, ∃ hjn : j≤L.length,
      let p : Fin L.length := ⟨j-1,by omega⟩
      let b (i : Fin L.length) := rankJump (M ／ {e}) L i
      let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
      D = addBasisAt b p ∧ b p = false ∧
      ∀ k : Fin (L.length+1),
        let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i
        let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
        let A := (basisFactor b x).coeff d
        let Bprev := previousCoeff (basisFactor b x) d
        let t := x p
        let P := quotientProduct D x
        linearNumerator B z d = P * (if k.val<j then t*(A-w*Bprev) else w*(A-t*Bprev)) := by
  obtain ⟨j,hj,hjl,hJ,hDj,hmark,hold⟩ := actual_greedy_order_insertions M L he hC hground
  let p : Fin L.length := ⟨j-1,by omega⟩
  let b (i : Fin L.length) := rankJump (M ／ {e}) L i
  let D (i : Fin L.length) := rankJump (M ＼ {e}) L i
  have hpval : p.val+1=j := by dsimp [p]; omega
  have hdb : D = addBasisAt b p := by
    funext i
    by_cases h : i=p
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
  refine ⟨j,hj,hjl,hdb,hp,?_⟩
  intro k
  let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i
  let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
  have hz : ∀ i, z (k.succAbove i)=x i := @Fin.insertNth_apply_succAbove L.length (fun _ => ℝ) k w x
  have hzk : z k=w := @Fin.insertNth_apply_same L.length (fun _ => ℝ) k w x
  have hk : k.val≤L.length := by omega
  have hm : B k=decide (k.val<j) := hmark k.val hk
  have hOld (i : Fin L.length) : B (k.succAbove i) = if k.val<j then b i else D i := by
    simpa only [B,succAbove_position] using hold k.val hk i.val i.isLt
  obtain ⟨H1,H2⟩ := linear_root_cases b x p hp k B z hz d
  rw [←hdb] at H1 H2
  change linearNumerator B z d = _
  by_cases H : k.val<j
  · rw [ite_eq_left H,H1 ⟨by simpa [H] using hm, fun i => by simpa [H] using hOld i⟩,hzk]
  · rw [ite_eq_right H,H2 ⟨by simpa [H] using hm, fun i => by simpa [H] using hOld i⟩,hzk]

#print axioms actual_linear_insertion_terms
end KiwiLean.Speyer.Structure
