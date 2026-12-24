module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearZeroSum
public import KiwiLean.SpeyerP2bcSupport.P2bMultiplicativeInsertion

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid
open scoped Classical BigOperators

noncomputable def localQuotientProduct {I : Type*} [Fintype I] (B : I → Bool)
    (x : I → ℝ) (v : ℝ) : ℝ :=
  ∏ i, if B i then 1 else 1+v*x i

noncomputable def localQuotientOrder {E : Type*} {n : ℕ} (M : Matroid E) (L : List E)
    (x : Fin n → ℝ) (v : ℝ) : ℝ :=
  localQuotientProduct (fun i : Fin n => rankJump M L i.val) x v / ratioPathDenom (List.ofFn x)

noncomputable def localQuotientSum {E : Type*} {n : ℕ} (M : Matroid E)
    (f : Fin n → E) (z : Fin n → ℝ) (v : ℝ) : ℝ :=
  ∑ s : FixedOrder n, localQuotientOrder M (List.ofFn (f ∘ s)) (z ∘ s) v

theorem localQuotientSum_reorder {E : Type*} {n : ℕ} (M : Matroid E)
    (f : Fin n → E) (z : Fin n → ℝ) (v : ℝ) (p : FixedOrder n) :
    localQuotientSum M (f ∘ p) (z ∘ p) v = localQuotientSum M f z v :=
  Equiv.sum_comp (Equiv.mulLeft p) (fun s : FixedOrder n =>
    localQuotientOrder M (List.ofFn (f ∘ s)) (z ∘ s) v)

theorem localQuotientProduct_insert_loop {E : Type*} (M : Matroid E) {e : E}
    (he : M.IsLoop e) (L : List E) (heL : e ∉ L)
    (x : Fin L.length → ℝ) (w v : ℝ) (k : Fin (L.length+1)) :
    localQuotientProduct (fun j : Fin (L.length+1) => rankJump M (L.insertIdx k.val e) j.val)
      (@Fin.insertNth L.length (fun _ => ℝ) k w x) v =
    (1+v*w) * localQuotientProduct (fun i : Fin L.length => rankJump (M ＼ {e}) L i.val) x v := by
  let B (i : Fin (L.length+1)) := rankJump M (L.insertIdx k.val e) i.val
  let z := @Fin.insertNth L.length (fun _ => ℝ) k w x
  have hk : k.val ≤ L.length := by omega
  have hmark : B k = false := loop_mark_jump M he L k.val hk
  have hold (i : Fin L.length) :
      B (k.succAbove i)=rankJump (M ＼ {e}) L i.val := by
    change rankJump M (L.insertIdx k.val e) (k.succAbove i).val = _
    rw [succAbove_position]
    by_cases h : i.val < k.val
    · rw [ite_eq_left h]
      exact rankJump_before M L heL i.val k.val h
    · rw [ite_eq_right h]
      exact loop_after_jump M he L heL i.val k.val hk (by omega)
  change localQuotientProduct B z v = _
  unfold localQuotientProduct
  dsimp only [z]
  rw [Fin.prod_univ_succAbove _ k,hmark,Fin.insertNth_apply_same]
  simp only [Bool.false_eq_true,ite_false]
  congr 1
  apply Finset.prod_congr rfl
  intro i _
  rw [hold,Fin.insertNth_apply_succAbove]

theorem localQuotient_loop_sum {E : Type*} (M : Matroid E) {e : E}
    (he : M.IsLoop e) (L : List E) (heL : e ∉ L) (x : Fin L.length → ℝ) (w v : ℝ)
    (hx : (List.ofFn x).Nodup) (hx0 : ∀ i, x i≠0) (hw : w∉List.ofFn x) (hw0 : w≠0) :
    (∑ k : Fin (L.length+1), localQuotientOrder M (L.insertIdx k.val e)
      (@Fin.insertNth L.length (fun _ => ℝ) k w x) v) =
    (1+v*w)*localQuotientOrder (M ＼ {e}) L x v := by
  let D := ratioPathDenom (List.ofFn x)
  let P := localQuotientProduct (fun i : Fin L.length => rankJump (M ＼ {e}) L i.val) x v
  have dn : D≠0 := ratioPathDenom_nonzero _ hx (fun t ht=>by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hx0 i)
  have HI := insertion_ratio_sum (List.ofFn x) w hx (fun t ht=>by
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp ht
    exact hx0 i) hw hw0
  calc
    _ = ∑ k : Fin (L.length+1), ((1+v*w)*P/D) *
        (D/ratioPathDenom ((List.ofFn x).insertIdx k.val w)) := by
      apply Finset.sum_congr rfl
      intro k _
      rw [localQuotientOrder,localQuotientProduct_insert_loop M he L heL,ofFn_insertNth]
      field_simp [dn]
      rfl
    _ = ((1+v*w)*P/D)*1 := by
      rw [← Finset.mul_sum]
      congr 1
      have E := Fin.sum_univ_eq_sum_range (fun j => D / ratioPathDenom ((List.ofFn x).insertIdx j w)) (L.length+1)
      rw [E]
      simpa only [D,List.length_ofFn] using HI
    _ = _ := by simp [mul_div_assoc,localQuotientOrder,P,D]

theorem localQuotient_global_loop {E : Type*} {n : ℕ} (M : Matroid E)
    (f : Fin (n+2) → E) (hf : Function.Injective f) (h0 : M.IsLoop (f 0))
    (z : Fin (n+2) → ℝ) (hz : Function.Injective z) (hn : ∀ i, z i≠0) (v : ℝ) :
    localQuotientSum M f z v =
      (1+v*z 0)*localQuotientSum (M ＼ {f 0}) (f ∘ Fin.succ) (z ∘ Fin.succ) v := by
  unfold localQuotientSum
  rw [sum_ordersByMark,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro s _
  let L := List.ofFn (fun i => f (s i).succ)
  let x (i : Fin (n+1)) := z (s i).succ
  have hL : L.length=n+1 := List.length_ofFn
  have hd : f 0∉L := by
    intro H
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp H
    exact Fin.succ_ne_zero (s i) (hf hi)
  have hx : (List.ofFn x).Nodup := nodup_ofFn_of_injective _
    (hz.comp (Fin.succ_injective _ |>.comp s.injective))
  have hw : z 0 ∉ List.ofFn x := by
    intro H
    obtain ⟨i,hi⟩ := List.mem_ofFn.mp H
    exact Fin.succ_ne_zero (s i) (hz hi)
  have H (l : ℕ) (hL' : L.length=l) (x' : Fin l → ℝ)
      (hx' : (List.ofFn x').Nodup) (hx0 : ∀ i, x' i≠0) (hw' : z 0∉List.ofFn x') :
      (∑ k : Fin (l+1), localQuotientOrder M (L.insertIdx k.val (f 0))
         (@Fin.insertNth l (fun _ => ℝ) k (z 0) x') v) =
      (1+v*z 0)*localQuotientOrder (M ＼ {f 0}) L x' v := by
    subst l
    exact localQuotient_loop_sum M h0 L hd x' (z 0) v hx' hx0 hw' (hn 0)
  simp_rw [Function.comp_def,ordersByMark_insertion,ofFn_insertNth]
  exact H (n+1) hL x hx (fun i=>hn _) hw

#print axioms localQuotient_global_loop
end KiwiLean.Speyer.Structure.Cells
