module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearActualSum
public import KiwiLean.SpeyerP2aSupport.SpeyerActualQuadraticGlobal

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid
open scoped BigOperators Polynomial Classical

noncomputable def localLinear {E : Type*} {n : ℕ} (M : Matroid E) (L : List E)
    (x : Fin n → ℝ) (d : ℕ) : ℝ :=
  linearNumerator (fun i => rankJump M L i.val) x d / adjacentDenom (List.ofFn x)

noncomputable def localLowerLinear {E : Type*} {n : ℕ} (M : Matroid E) (L : List E)
    (x : Fin n → ℝ) (d : ℕ) : ℝ :=
  quotientProduct (fun i => rankJump M L i.val) x *
    previousCoeff (basisFactor (fun i => rankJump M L i.val) x) d / adjacentDenom (List.ofFn x)

theorem local_linear_difference_of_length {E : Type*} (M : Matroid E) {e : E}
    (L : List E) (n : ℕ) (hL : L.length = n+1)
    (he : M.IsNonloop e) (hC : ¬M.IsColoop e) (hground : {x | x∈L} = M.E \ {e})
    (x : Fin (n+1) → ℝ) (w : ℝ) (d : ℕ)
    (hx : (List.ofFn x).Nodup) (hw : w∉List.ofFn x) :
    (∑ k : Fin (n+2), localLinear M (L.insertIdx k.val e)
      (@Fin.insertNth (n+1) (fun _ => ℝ) k w x) d) =
      localLinear (M ＼ {e}) L x d + localLowerLinear (M ／ {e}) L x d := by
  have H (l : ℕ) (hl : 0<l) (hL' : L.length=l) (x' : Fin l → ℝ)
      (hx' : (List.ofFn x').Nodup) (hw' : w∉List.ofFn x') :
      (∑ k : Fin (l+1),linearNumerator
         (fun (i : Fin (l+1)) => rankJump M (L.insertIdx k.val e) i.val)
         (@Fin.insertNth l (fun _ => ℝ) k w x') d /
         adjacentDenom ((List.ofFn x').insertIdx k.val w)) =
       linearNumerator (fun i => rankJump (M ＼ {e}) L i.val) x' d / adjacentDenom (List.ofFn x') +
       quotientProduct (fun i => rankJump (M ／ {e}) L i.val) x' *
         previousCoeff (basisFactor (fun i => rankJump (M ／ {e}) L i.val) x') d / adjacentDenom (List.ofFn x') := by
    subst l
    exact actual_linear_insertion_sum M L hl he hC hground x' w d hx' hw'
  simpa only [localLinear,localLowerLinear,ofFn_insertNth] using H (n+1) (by omega) hL x hx hw

theorem actual_global_linear_dc {E : Type*} (M : Matroid E) {e : E}
    (n : ℕ) (f : Fin (n+2) → E) (hf : Function.Injective f)
    (hF : Set.range f = M.E) (h0 : f 0 = e)
    (he : M.IsNonloop e) (hC : ¬M.IsColoop e)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (d : ℕ) :
    let old (s : FixedOrder (n+1)) := List.ofFn (fun i => f (s i).succ)
    let x (s : FixedOrder (n+1)) (i : Fin (n+1)) := z (s i).succ
    (∑ s : FixedOrder (n+2), localLinear M
      (List.ofFn (fun i => f (s i))) (fun i => z (s i)) d) =
      (∑ s : FixedOrder (n+1), localLinear (M ＼ {e}) (old s) (x s) d) +
      (∑ s : FixedOrder (n+1), localLowerLinear (M ／ {e}) (old s) (x s) d) := by
  dsimp only
  rw [sum_ordersByMark,←Finset.sum_add_distrib]
  apply Finset.sum_congr rfl
  intro s _
  let L := List.ofFn (fun i => f (s i).succ)
  let x (i : Fin (n+1)) := z (s i).succ
  have hL : L.length=n+1 := List.length_ofFn
  have hR : {y | y∈L} = M.E \ {e} := by
    change {y | y∈List.ofFn (fun i => f (s i).succ)} = _
    have H : {y | y∈List.ofFn (fun i => f (s i).succ)} = Set.range (fun i => f (s i).succ) := by
      ext y
      exact List.mem_ofFn
    rw [H, old_traversal_range f hf s, hF,h0]
  have hx : (List.ofFn x).Nodup := nodup_ofFn_of_injective _
    (hz.comp (Fin.succ_injective _ |>.comp s.injective))
  have hw : z 0 ∉ List.ofFn x := by
    intro H
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp H
    exact Fin.succ_ne_zero (s i) (hz hi)
  simp_rw [ordersByMark_insertion,ofFn_insertNth,h0]
  exact local_linear_difference_of_length M L n hL he hC hR x (z 0) d hx hw

#print axioms actual_global_linear_dc
end KiwiLean.Speyer.Structure
