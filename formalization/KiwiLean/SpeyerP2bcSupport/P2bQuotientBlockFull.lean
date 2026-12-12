module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerGroundChart
public import KiwiLean.SpeyerP2bcSupport.P2bQuotientBlockLoop
public import KiwiLean.SpeyerP2bcSupport.P2bQuotientBlockConstant

@[expose] public section
namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid MvPolynomial
open scoped Classical BigOperators

theorem ratioPathDenom_ofFn (n : ℕ) (a : Fin (n+1) → ℝ) :
    ratioPathDenom (List.ofFn a) = ∏ k : Fin n, (1-a k.succ/a k.castSucc) := by
  induction n with
  | zero => simp [List.ofFn_succ,ratioPathDenom]
  | succ n ih =>
    rw [List.ofFn_succ,Fin.prod_univ_succ]
    have J : ratioPathDenom (a 0 :: List.ofFn (fun i : Fin (n+1) => a i.succ)) =
        (1-a (Fin.succ (0 : Fin (n+1)))/a 0) *
        ratioPathDenom (List.ofFn (fun i : Fin (n+1) => a i.succ)) := by
      conv_lhs => rw [List.ofFn_succ]
      conv_rhs => rhs; rw [List.ofFn_succ]
      rfl
    rw [J,ih]
    congr 1

theorem localQuotient_loopless {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hN : ∀ i, M.IsNonloop (f i)) (z : Fin (n+2) → ℝ)
    (hz : Function.Injective z) (hn : ∀ i, z i≠0) (v : ℝ) :
    localQuotientSum M f z v = 1 := by
  have H := quotient_chamber_loopless_value (M.comap f)
    (fun i=>(chart_nonloop M f i).mpr (hN i)) v z hz
  rw [← H]
  unfold localQuotientSum
  apply Finset.sum_congr rfl
  intro s _
  rw [localQuotientOrder,ratioPathDenom_ofFn]
  let B := ∏ k : Fin (n+2), if orderBasisFlag (M.comap f) s k then (1:ℝ) else 1+v*z (s k)
  have fB : localQuotientProduct
      (fun i : Fin (n+2) => rankJump M (List.ofFn (f ∘ s)) i.val) (z ∘ s) v = B := by
    simp only [localQuotientProduct,B,chart_jump,Function.comp_apply]
  have flip (k : Fin (n+1)) :
      1-z (s k.succ)/z (s k.castSucc) =
        (z (s k.castSucc)-z (s k.succ))/z (s k.castSucc) := by
    field_simp [hn]
  have np : ∏ k : Fin (n+1), z (s k.castSucc) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun k _=>hn _)
  rw [fB]
  simp only [Function.comp_apply,flip,Finset.prod_div_distrib]
  unfold quotientWeight pathDen
  simp only [map_prod,quotientFactor,map_mul,map_sub,eval_X]
  have Q (k : Fin (n+2)) :
      eval z (if orderBasisFlag (M.comap f) s k then 1 else 1+C v*X (s k)) =
        if orderBasisFlag (M.comap f) s k then 1 else 1+v*z (s k) := by
    split <;> simp
  have V (k : Fin (n+2)) : eval z (if k.val=n+1 then 1 else X (s k)) =
      if k.val=n+1 then 1 else z (s k) := by
    split <;> simp
  simp only [decide_eq_true_eq,Q,V,Finset.prod_mul_distrib]
  have slots : (∏ k : Fin (n+2), if k.val=n+1 then 1 else z (s k)) =
      ∏ k : Fin (n+1), z (s k.castSucc) := by
    rw [Fin.prod_univ_castSucc]
    simp only [Fin.val_last,ite_true,mul_one]
    exact Finset.prod_congr rfl (fun k _=>ite_eq_right k.isLt.ne)
  rw [slots,div_div_eq_mul_div]

theorem localQuotientSum_eq_loop_product {E : Type*} (n : ℕ) (M : Matroid E)
    (f : Fin (n+1) → E) (hf : Function.Injective f) (hF : range f = M.E)
    (z : Fin (n+1) → ℝ) (hz : Function.Injective z) (hn : ∀ i, z i≠0) (v : ℝ) :
    localQuotientSum M f z v = ∏ i : Fin (n+1), if M.IsLoop (f i) then 1+v*z i else 1 := by
  induction n generalizing M with
  | zero =>
    have H (s : FixedOrder 1) : s = Equiv.refl _ := Equiv.ext (fun i=>Subsingleton.elim _ _)
    unfold localQuotientSum localQuotientOrder localQuotientProduct
    rw [Finset.sum_eq_single_of_mem (Equiv.refl _) (Finset.mem_univ _)]
    · have C : rankJump M (List.ofFn f) 0 = !(decide (M.IsLoop (f 0))) := by
        unfold rankJump
        simp only [List.take_zero,List.ofFn_succ,List.ofFn_zero,List.take_succ_cons,
          List.take_zero,List.mem_nil_iff]
        have he : f 0∈M.E := hF ▸ mem_range_self 0
        by_cases hl : M.IsLoop (f 0)
        · rw [show {x | x∈[f 0]} = {f 0} by ext; simp,hl.eRk_eq]
          simp [hl]
        · have non := M.isNonloop_of_not_isLoop he hl
          rw [show {x | x∈[f 0]} = {f 0} by ext; simp,non.eRk_eq]
          simp [hl]
      have C' : rankJump M [f 0] 0 = !(decide (M.IsLoop (f 0))) := by simpa [List.ofFn_succ] using C
      simp [ratioPathDenom,List.ofFn_succ,C']
    · intro s _ h
      exact (h (H s)).elim
  | succ n ih =>
    by_cases hL : ∃ i, M.IsLoop (f i)
    · obtain ⟨i,hi⟩ := hL
      let p : FixedOrder (n+2) := Equiv.swap 0 i
      let f' := f ∘ p
      let z' := z ∘ p
      have hF' : range f'=M.E := by
        rw [show f'=f ∘ p from rfl,Set.range_comp,Set.range_eq_univ.mpr p.surjective,Set.image_univ,hF]
      have hL' : M.IsLoop (f' 0) := by simpa [f',p] using hi
      have hF'' : range (f' ∘ Fin.succ)=(M ＼ {f' 0}).E := by
        rw [delete_ground,←hF',Set.range_comp,Fin.range_succ,
          image_compl_eq_range_sdiff_image (hf.comp p.injective),image_singleton]
      have hPr : (∏ i : Fin (n+2), if M.IsLoop (f i) then 1+v*z i else 1) =
          ∏ i : Fin (n+2), if M.IsLoop (f' i) then 1+v*z' i else 1 :=
        (Equiv.prod_comp p (fun i=>if M.IsLoop (f i) then 1+v*z i else 1)).symm
      rw [hPr,← localQuotientSum_reorder M f z v p,
        localQuotient_global_loop _ _ (hf.comp p.injective) hL' _ (hz.comp p.injective) (fun j=>hn _) v,
        ih _ _ ((hf.comp p.injective).comp (Fin.succ_injective _)) hF'' _
          ((hz.comp p.injective).comp (Fin.succ_injective _)) (fun j=>hn _),
        Fin.prod_univ_succ (fun i : Fin (n+2) => if M.IsLoop (f' i) then 1+v*z' i else 1),ite_eq_left hL']
      congr 1
      apply Finset.prod_congr rfl
      intro j _
      have ne : f' j.succ ≠ f' 0 := fun h=>Fin.succ_ne_zero _ ((hf.comp p.injective) h)
      have lp : (M ＼ {f' 0}).IsLoop (f' j.succ) ↔ M.IsLoop (f' j.succ) := by
        simp [delete_isLoop_iff,ne]
      change (if (M ＼ {f' 0}).IsLoop (f' j.succ) then 1+v*z' j.succ else 1) = _
      rw [lp]
    · have hN (i : Fin (n+2)) : M.IsNonloop (f i) :=
        M.isNonloop_of_not_isLoop (hF ▸ mem_range_self i) (fun h=>hL ⟨i,h⟩)
      rw [localQuotient_loopless _ _ hN _ hz hn]
      exact (Finset.prod_eq_one (fun i _=>ite_eq_right (hN i).not_isLoop)).symm

#print axioms localQuotientSum_eq_loop_product
end KiwiLean.Speyer.Structure.Cells
