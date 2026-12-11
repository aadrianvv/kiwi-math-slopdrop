module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerMixedQuotientLocal

@[expose] public section

namespace KiwiLean.Speyer.Structure.Cells
open Set Matroid Polynomial
open scoped BigOperators Classical
variable {E : Type*}

theorem localQBy_singleton_nonloop (M : Matroid E) (f : Fin 1 → E) (z : Fin 1 → ℝ)
    (hN : M.IsNonloop (f 0)) : localQBy M f z = 1 := by
  unfold localQBy
  rw [Finset.sum_eq_single_of_mem (Equiv.refl _) (Finset.mem_univ _)]
  · rw [localLinear_at_zero]
    simp [List.ofFn_succ,adjacentDenom,quotientProduct,rankJump,eRk_singleton_eq_one_iff.mpr hN]
  · intro s _ h
    apply (h (Equiv.ext (fun i => Fin.ext (by have H := (s i).isLt; have K := i.isLt; change (s i).val = i.val; omega)))).elim

theorem localQBy_loopless (n : ℕ) (M : Matroid E) (f : Fin (n+1) → E)
    (hf : Function.Injective f) (hF : range f = M.E) (z : Fin (n+1) → ℝ) (hz : Function.Injective z)
    (hN : ∀ i, M.IsNonloop (f i)) :
    localQBy M f z = if M.eRank=1 then 1 else 0 := by
  induction n generalizing M with
  | zero =>
    rw [localQBy_singleton_nonloop M f z (hN 0)]
    have H : M.E={f 0} := by rw [←hF]; ext e; simp [show (∀ i : Fin 1, i=0) from fun i => Subsingleton.elim _ _,eq_comm]
    rw [eRank_def,H,eRk_singleton_eq_one_iff.mpr (hN 0)]
    rfl
  | succ n ih =>
    by_cases C : M.IsColoop (f 0)
    · rw [localQBy_special M f hf z hz 0 true (by simpa using C)]
      have H : M.eRank≠1 := by
        intro h
        obtain ⟨B,hB,hBi⟩ := (hN 1).exists_mem_isBase
        have hbc : B.encard=1 := hB.encard_eq_eRank.trans h
        obtain ⟨e,he⟩ := encard_eq_one.mp hbc
        have H₁ : f 1=e := by rw [he] at hBi; exact hBi
        have H₀ : f 0=e := by simpa [he] using C.mem_of_isBase hB
        exact Fin.zero_ne_one (hf (H₀.trans H₁.symm))
      rw [ite_eq_right H]
    · have hD : (M ＼ {f 0}).eRank = M.eRank := deletion_rank_eq_of_not_coloop M C
      have hNF (i : Fin (n+1)) : (M ＼ {f 0}).IsNonloop ((f ∘ Fin.succ) i) :=
        delete_isNonloop_iff.mpr ⟨hN i.succ,fun h => Fin.succ_ne_zero i (hf h)⟩
      have hFD : range (f ∘ Fin.succ) = (M ＼ {f 0}).E := by
        rw [delete_ground,←hF,Set.range_comp,Fin.range_succ, image_compl_eq_range_sdiff_image hf,image_singleton]
      rw [localQBy_delete M f hf hF z hz (hN 0) C,ih _ _ (hf.comp (Fin.succ_injective _)) hFD
        _ (hz.comp (Fin.succ_injective _)) hNF,hD]

theorem localQBy_full {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (hF : range f = M.E) (z : Fin (n+2) → ℝ) (hz : Function.Injective z) :
    localQBy M f z = if M.eRank=1 ∧ (∀ i, M.IsNonloop (f i)) then 1 else 0 := by
  by_cases H : ∀ i, M.IsNonloop (f i)
  · rw [localQBy_loopless _ M f hf hF z hz H]
    simp [H]
  · have hn := not_forall.mp H
    obtain ⟨i,hi⟩ := hn
    have low : M.IsLoop (f i) := M.isLoop_of_not_isNonloop (hF ▸ mem_range_self i) hi
    rw [localQBy_special M f hf z hz i false low]
    simp [H]

#print axioms localQBy_full
end KiwiLean.Speyer.Structure.Cells
