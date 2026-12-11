module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearZero

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem insertionWeight_total_zero {n : ℕ} (hn : 0<n) (f : ℕ → ℝ) :
    (∑ i∈Finset.range (n+1), insertionWeight n f i) = 0 := by
  rw [Finset.sum_range_succ,insertion_before_pivot hn hn le_rfl,insertionWeight,
    ite_eq_right hn.ne',ite_eq_left rfl,neg_add_cancel]

theorem actual_linear_special_sum {E : Type*} (M : Matroid E) {e : E} (L : List E)
    (hn : 0<L.length) (heL : e ∉ L)
    (c : Bool) (hc : if c then M.IsColoop e else M.IsLoop e)
    (x : Fin L.length → ℝ) (w : ℝ) (d : ℕ)
    (hx : (List.ofFn x).Nodup) (hw : w∉List.ofFn x) :
    (∑ k : Fin (L.length+1), linearNumerator
       (fun (i : Fin (L.length+1)) => rankJump M (L.insertIdx k.val e) i.val)
       (@Fin.insertNth L.length (fun _ => ℝ) k w x) d /
       adjacentDenom ((List.ofFn x).insertIdx k.val w)) = 0 := by
  let V := List.ofFn x
  let b (i : Fin L.length) := rankJump (M ＼ {e}) L i
  let P := (if c then 1 else w) * quotientProduct b x *
    (((if c then 1+C (-w)*X else 1)*basisFactor b x).coeff d)
  let a (i : ℕ) := 1/(w-V.getD (i-1) 0)
  have hV : V.length=L.length := List.length_ofFn
  have hVnz := denom_ne_zero_of_nodup V hx
  calc
    _ = ∑ k : Fin (L.length+1), (P / adjacentDenom V) * insertionWeight L.length a k.val := by
      apply Finset.sum_congr rfl
      intro k _
      rw [linear_special_num M L heL c hc x w d k]
      have E := actual_denominator_ratio V (by rwa [hV]) hx w hw k.val (by rw [hV]; omega)
      rw [hV] at E
      change adjacentDenom V / adjacentDenom (V.insertIdx k.val w) = insertionWeight L.length a k.val at E
      rw [←E]
      change P / adjacentDenom (V.insertIdx k.val w) = _
      field_simp [hVnz]
    _ = _ := by
      rw [←Finset.mul_sum,Fin.sum_univ_eq_sum_range (insertionWeight L.length a) (L.length+1),
        insertionWeight_total_zero hn, mul_zero]

theorem actual_global_linear_special {E : Type*} (M : Matroid E) {e : E}
    (n : ℕ) (f : Fin (n+2) → E) (hf : Function.Injective f) (h0 : f 0=e)
    (c : Bool) (hc : if c then M.IsColoop e else M.IsLoop e)
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (d : ℕ) :
    (∑ s : FixedOrder (n+2), localLinear M
      (List.ofFn (fun i => f (s i))) (fun i => z (s i)) d) = 0 := by
  rw [sum_ordersByMark]
  apply Finset.sum_eq_zero
  intro s _
  let L := List.ofFn (fun i => f (s i).succ)
  let x (i : Fin (n+1)) := z (s i).succ
  have hL : L.length=n+1 := List.length_ofFn
  have hd : e∉L := by
    intro H
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp H
    exact Fin.succ_ne_zero (s i) (hf (hi.trans h0.symm))
  have hx : (List.ofFn x).Nodup := nodup_ofFn_of_injective _
    (hz.comp (Fin.succ_injective _ |>.comp s.injective))
  have hw : z 0 ∉ List.ofFn x := by
    intro H
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp H
    exact Fin.succ_ne_zero (s i) (hz hi)
  have H (l : ℕ) (hl : 0<l) (hL' : L.length=l) (x' : Fin l → ℝ)
      (hx' : (List.ofFn x').Nodup) (hw' : z 0∉List.ofFn x') :
      (∑ k : Fin (l+1),localLinear M (L.insertIdx k.val e)
         (@Fin.insertNth l (fun _ => ℝ) k (z 0) x') d) = 0 := by
    subst l
    simpa only [localLinear,ofFn_insertNth] using actual_linear_special_sum M L hl hd c hc x' (z 0) d hx' hw'
  simp_rw [ordersByMark_insertion,ofFn_insertNth,h0]
  exact H (n+1) (by omega) hL x hx hw

#print axioms actual_global_linear_special
end KiwiLean.Speyer.Structure
