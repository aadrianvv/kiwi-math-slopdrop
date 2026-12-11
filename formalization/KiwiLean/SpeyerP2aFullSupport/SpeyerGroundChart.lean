module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearNonnegative
public import KiwiLean.SpeyerP2aFullSupport.SpeyerQuadraticLowRank

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

theorem chart_ground {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n → E)
    (hF : Set.range f = M.E) : (M.comap f).E = univ := by
  rw [comap_ground_eq,←hF]
  simp

theorem chart_rank {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n → E)
    (hF : Set.range f = M.E) : (M.comap f).eRank = M.eRank := by
  rw [eRank_def,chart_ground M f hF,eRk_comap,image_univ,hF,eRk_ground]

theorem chart_prefix_image {E : Type*} {n : ℕ} (f : Fin n → E) (s : FinOrder n) (k : ℕ) :
    f '' orderPrefixSet s k = {x | x∈(List.ofFn (f ∘ s)).take k} := by
  rw [orderPrefix_list]
  ext x
  change x∈f '' {y | y∈(List.ofFn s).take k} ↔ x∈(List.ofFn (f ∘ s)).take k
  rw [←List.map_ofFn,←List.map_take,List.mem_map]
  rfl

theorem chart_jump {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n → E)
    (s : FinOrder n) (k : Fin n) :
    orderBasisFlag (M.comap f) s k = rankJump M (List.ofFn (f ∘ s)) k.val := by
  rw [orderFlag_eq_rankJump,rankJump,rankJump,←orderPrefix_list,←orderPrefix_list,eRk_comap,eRk_comap,
    chart_prefix_image,chart_prefix_image]

theorem chart_nonloop {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n → E)
    (i : Fin n) : (M.comap f).IsNonloop i ↔ M.IsNonloop (f i) := by
  rw [←eRk_singleton_eq_one_iff, eRk_comap, image_singleton, eRk_singleton_eq_one_iff]

theorem chart_coloop {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n → E)
    (hf : Function.Injective f) (hF : Set.range f = M.E) (i : Fin n) :
    (M.comap f).IsColoop i ↔ M.IsColoop (f i) := by
  have G : f '' f ⁻¹' M.E = M.E := image_preimage_eq_of_subset hF.ge
  rw [isColoop_iff_forall_mem_isBase,isColoop_iff_forall_mem_isBase]
  constructor
  · intro H B hB
    let B' := f ⁻¹' B
    have H' : f '' B' = B := by rw [image_preimage_eq_of_subset]; exact hB.subset_ground.trans hF.ge
    have hb' : (M.comap f).IsBase B' := by
      rw [comap_isBase_iff,H',G,isBasis_ground_iff]
      exact ⟨hB,hf.injOn,fun x hx => hB.subset_ground hx⟩
    exact H hb'
  · intro H B hB
    have h' := (comap_isBase_iff.mp hB).1
    rw [G,isBasis_ground_iff] at h'
    obtain ⟨j,hj,hji⟩ := H h'
    exact (hf hji) ▸ hj

theorem actual_chart_quadratic {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (hF : Set.range f = M.E)
    (hN : ∀ i, M.IsNonloop (f i)) (hC : ∀ i, ¬M.IsColoop (f i))
    (T : Fin (n+2) → ℝˣ) (hT : Function.Injective T) (a : Fin (n+2) → ℝ)
    (ha : Function.Injective a) :
    -(classicalHPoly (M.comap f) (fun i => (T i : ℝ))).coeff 2 =
      if M.eRank.toNat<2 then 0 else
        ∑ s : FixedOrder (n+2), localQuadratic M (List.ofFn (f ∘ s)) (a ∘ s) (M.eRank.toNat-2) := by
  have g : (M.comap f).E=univ := chart_ground M f hF
  have N : ∀ i, (M.comap f).IsNonloop i := fun i => (chart_nonloop M f i).mpr (hN i)
  have C : ∀ i, ¬(M.comap f).IsColoop i := fun i => (chart_coloop M f hf hF i).not.mpr (hC i)
  by_cases h : M.eRank.toNat<2
  · rw [ite_eq_left h,classicalHPoly_low_rank _ g _ (by rwa [chart_rank M f hF]),neg_zero]
  · rw [ite_eq_right h]
    have hr : 2≤(M.comap f).eRank.toNat := by rw [chart_rank M f hF]; omega
    rw [classical_normalized_quadratic _ g N C hr T hT a ha,chart_rank M f hF]
    apply Finset.sum_congr rfl
    intro s _
    unfold localQuadratic
    simp_rw [←orderFlag_eq_rankJump,chart_jump]

#print axioms actual_chart_quadratic
end KiwiLean.Speyer.Structure
