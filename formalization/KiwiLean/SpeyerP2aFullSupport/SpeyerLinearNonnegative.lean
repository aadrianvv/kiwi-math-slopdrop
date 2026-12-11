module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerRawTwoPoint

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem rawLinear_nonnegative {E : Type*} (n : ℕ) (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (hF : Set.range f = M.E) (z : Fin (n+2) → ℝ)
    (hz : Function.Injective z) : 0 ≤ rawLinearBy M f z := by
  induction n generalizing M with
  | zero =>
    by_cases hel : ∃ i, M.IsLoop (f i)
    · obtain ⟨i,h⟩ := hel
      rw [rawLinear_loop_coloop M f hf z hz i false h]
    by_cases hec : ∃ i, M.IsColoop (f i)
    · obtain ⟨i,h⟩ := hec
      rw [rawLinear_loop_coloop M f hf z hz i true h]
    have hN (i) : M.IsNonloop (f i) :=
      (M.isNonloop_iff_notMem_loops (hF ▸ Set.mem_range_self i)).mpr (fun H => hel ⟨i,H⟩)
    rw [rawLinear_two_nontrivial M f hf hF z hz hN (fun i H => hec ⟨i,H⟩)]
    norm_num
  | succ n ih =>
    by_cases hel : ∃ i, M.IsLoop (f i)
    · obtain ⟨i,h⟩ := hel
      rw [rawLinear_loop_coloop M f hf z hz i false h]
    by_cases hec : ∃ i, M.IsColoop (f i)
    · obtain ⟨i,h⟩ := hec
      rw [rawLinear_loop_coloop M f hf z hz i true h]
    have he : M.IsNonloop (f 0) :=
      (M.isNonloop_iff_notMem_loops (hF ▸ Set.mem_range_self 0)).mpr (fun H => hel ⟨0,H⟩)
    have hc : ¬M.IsColoop (f 0) := fun H => hec ⟨0,H⟩
    rw [rawLinear_dc M f hf hF z hz he hc]
    have H := old_traversal_range f hf (Equiv.refl (Fin (n+2)))
    have Hr : Set.range (f ∘ Fin.succ) = M.E \ {f 0} := by simpa [hF,Function.comp_def] using H
    exact add_nonneg
      (ih _ _ (hf.comp (Fin.succ_injective _)) (by rw [Hr,delete_ground]) _ (hz.comp (Fin.succ_injective _)))
      (ih _ _ (hf.comp (Fin.succ_injective _)) (by rw [Hr,contract_ground]) _ (hz.comp (Fin.succ_injective _)))

theorem linearNumerator_order {n : ℕ} (M : Matroid (Fin (n+2))) (a : Fin (n+2) → ℝ)
    (s : FinOrder (n+2)) :
    linearNumerator (orderBasisFlag M s) (a ∘ s) ((orderA M s).card-1) =
       (∏ k∈orderQ M s, a (s k)) *
         (∏ k∈orderA M s, (1+C (-a (s k))*X)).coeff ((orderA M s).card-1) := by
  unfold linearNumerator basisFactor quotientProduct
  rw [orderQ,orderA,Finset.prod_filter,Finset.prod_filter]
  congr 1
  apply Finset.prod_congr rfl
  intro k _
  cases orderBasisFlag M s k <;> rfl

theorem rawLinear_is_H_one {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i) (hr : 1≤M.eRank.toNat)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) :
    (classicalHPoly M (fun i => (T i : ℝ))).coeff 1 = rawLinearBy M id a := by
  rw [classicalHPoly_coeff_one M hM hN hC hr T hT a ha,rawLinearBy,ite_eq_right (by omega)]
  apply Finset.sum_congr rfl
  intro s _
  rw [localLinear,Function.id_comp]
  simp_rw [←orderFlag_eq_rankJump,←orderA_card M hM s,linearNumerator_order,adjacentDenom_ofFn]
  rfl

theorem classicalHPoly_linear_nonnegative {n : ℕ} (M : Matroid (Fin (n+2))) (hM : M.E = Set.univ)
    (hN : ∀ i, M.IsNonloop i) (hC : ∀ i, ¬M.IsColoop i)
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) :
    0 ≤ (classicalHPoly M (fun i => (T i : ℝ))).coeff 1 := by
  have hm : 1≤M.eRank.toNat := by
    have H := M.eRk_mono (Set.singleton_subset_iff.mpr (hN 0).mem_ground)
    rw [(hN 0).eRk_eq,eRk_ground] at H
    have hfin : M.eRank ≠ ⊤ := by
      rw [eRank_def]
      exact (M.isRkFinite_of_finite (Set.toFinite _)).eRk_lt_top.ne
    simpa using ENat.toNat_le_toNat H hfin
  have ha : Function.Injective (fun i => (T i : ℝ)) := fun _ _ H => hT (Units.ext H)
  rw [rawLinear_is_H_one M hM hN hC hm T hT _ ha]
  exact rawLinear_nonnegative n M id Function.injective_id (by rw [Set.range_id,hM]) _ ha

#print axioms classicalHPoly_linear_nonnegative
end KiwiLean.Speyer.Structure
