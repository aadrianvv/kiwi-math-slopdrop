module

public import KiwiLean.SpeyerP2aFullSupport.SpeyerLinearZeroSum
public import KiwiLean.SpeyerP2aFullSupport.SpeyerQuadraticNormalize
public import KiwiLean.SpeyerP2aFullSupport.SpeyerTwoPoint

@[expose] public section

namespace KiwiLean.Speyer.Structure
open Set Matroid Polynomial
open scoped BigOperators Polynomial Classical

noncomputable def rawLinearBy {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n → E)
    (z : Fin n → ℝ) : ℝ :=
  if M.eRank.toNat=0 then 0
  else ∑ s : FixedOrder n, localLinear M (List.ofFn (f ∘ s)) (z ∘ s) (M.eRank.toNat-1)

theorem rawLinear_reorder {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin n → E) (z : Fin n → ℝ)
    (p : FixedOrder n) :
    rawLinearBy M (f ∘ p) (z ∘ p) = rawLinearBy M f z := by
  unfold rawLinearBy
  split
  · rfl
  · exact Equiv.sum_comp (Equiv.mulLeft p) (fun s : FixedOrder n => localLinear M (List.ofFn (f ∘ s)) (z ∘ s) (M.eRank.toNat-1))

theorem rawLinear_loop_coloop {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (z : Fin (n+2) → ℝ) (hz : Function.Injective z)
    (i : Fin (n+2)) (c : Bool) (hc : if c then M.IsColoop (f i) else M.IsLoop (f i)) :
    rawLinearBy M f z=0 := by
  let p : FixedOrder (n+2) := Equiv.swap 0 i
  rw [←rawLinear_reorder M f z p,rawLinearBy]
  split
  · rfl
  · exact actual_global_linear_special M n (f ∘ p) (hf.comp p.injective)
      (by simp [p]) c hc (z ∘ p) (hz.comp p.injective) _

theorem deletion_rank_eq_of_not_coloop {E : Type*} (M : Matroid E) {e : E}
    (hC : ¬M.IsColoop e) : (M ＼ {e}).eRank = M.eRank := by
  obtain ⟨B,hB,h⟩ : ∃ B, M.IsBase B ∧ e ∉ B := by
    simpa [isColoop_iff_forall_mem_isBase] using hC
  have B' : (M ＼ {e}).IsBase B := delete_isBase_iff.mpr (hB.isBasis_ground.isBasis_subset (subset_sdiff.mpr ⟨hB.subset_ground, disjoint_singleton_right.mpr h⟩) sdiff_subset)
  exact B'.encard_eq_eRank.symm.trans hB.encard_eq_eRank

theorem contraction_rank_add_one {E : Type*} (M : Matroid E) {e : E}
    (hN : M.IsNonloop e) : (M ／ {e}).eRank + 1 = M.eRank := by
  have H := contract_singleton_rank_add_one M hN (M.E \ {e}) (by simp)
  have hE : insert e (M ／ {e}).E = M.E := by rw [contract_ground,insert_sdiff_self_of_mem hN.mem_ground]
  rw [←contract_ground, eRk_ground, hE, eRk_ground] at H
  exact H

theorem rawLinear_dc {E : Type*} {n : ℕ} (M : Matroid E) (f : Fin (n+2) → E)
    (hf : Function.Injective f) (hF : Set.range f = M.E) (z : Fin (n+2) → ℝ) (hz : Function.Injective z)
    (he : M.IsNonloop (f 0)) (hc : ¬M.IsColoop (f 0)) :
    rawLinearBy M f z =
      rawLinearBy (M ＼ {f 0}) (f ∘ Fin.succ) (z ∘ Fin.succ) +
      rawLinearBy (M ／ {f 0}) (f ∘ Fin.succ) (z ∘ Fin.succ) := by
  have hFin : M.eRank ≠ ⊤ := by
    rw [eRank_def]
    exact (M.isRkFinite_of_finite (hF ▸ Set.finite_range f)).eRk_lt_top.ne
  have hK := contraction_rank_add_one M he
  have hD := deletion_rank_eq_of_not_coloop M hc
  have hCK : (M ／ {f 0}).eRank ≠ ⊤ := by
    intro ht
    rw [ht,top_add] at hK
    exact hFin hK.symm
  have hR : (M ／ {f 0}).eRank.toNat + 1 = M.eRank.toNat := by
    have H := congrArg ENat.toNat hK
    simpa [ENat.toNat_add hCK (by simp : (1:ℕ∞) ≠ ⊤)] using H
  have hm : M.eRank.toNat ≠ 0 := by omega
  simp only [rawLinearBy,hm,ite_false,hD,Function.comp_def]
  rw [actual_global_linear_dc M n f hf hF rfl he hc z hz]
  congr 1
  by_cases hk : (M ／ {f 0}).eRank.toNat=0
  · rw [ite_eq_left hk]
    apply Finset.sum_eq_zero
    intro s _
    have hs : M.eRank.toNat-1=0 := by omega
    simp [localLowerLinear,previousCoeff,hs]
  · rw [ite_eq_right hk]
    apply Finset.sum_congr rfl
    intro s _
    have hs : M.eRank.toNat-1≠0 := by omega
    have H : M.eRank.toNat-1-1=(M ／ {f 0}).eRank.toNat-1 := by omega
    simp [localLowerLinear,previousCoeff,hs,H,localLinear,linearNumerator]

#print axioms rawLinear_dc
end KiwiLean.Speyer.Structure
