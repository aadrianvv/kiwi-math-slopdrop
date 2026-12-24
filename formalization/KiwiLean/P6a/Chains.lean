module

public import KiwiLean.P6a.Realizes
public import Mathlib.Order.Sigma
public import Mathlib.Data.Fintype.Sigma
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Fintype.CardEmbedding

/-! Counts for a disjoint union of finite chains. -/
@[expose] public section
namespace KiwiLean.P6a
open Finset
open scoped Classical
noncomputable section

variable {I : Type} [Fintype I] [DecidableEq I] (m : I → ℕ)

private abbrev Chains := Σ i, Fin (m i)

private theorem chain_comparisons :
    2 * comparisons (Chains m) + Fintype.card (Chains m) = ∑ i, (m i)^2 := by
  have count : (∑ x : Chains m, ∑ y : Chains m, if x.1 = y.1 then 1 else 0 : ℕ) =
      ∑ i, (m i)^2 := by
    have row (x : Chains m) :
        (∑ y : Chains m, if x.1 = y.1 then 1 else 0 : ℕ) = m x.1 := by
      rw [Fintype.sum_sigma]
      change (∑ i, ∑ _ : Fin (m i), if x.1 = i then 1 else 0 : ℕ) = _
      simp only [sum_const, card_univ, Fintype.card_fin, smul_eq_mul, mul_ite, mul_one, mul_zero]
      simp
    simp_rw [row]
    rw [Fintype.sum_sigma]
    simp [sq]
  have ltcount : (∑ x : Chains m, ∑ y : Chains m, if x < y then 1 else 0 : ℕ) =
      comparisons (Chains m) := by
    rw [← Fintype.sum_prod_type (fun p : Chains m × Chains m ↦ if p.1 < p.2 then 1 else 0),
      sum_boole, Nat.cast_id]
    rfl
  have diag : (∑ x : Chains m, ∑ y : Chains m, if x = y then 1 else 0 : ℕ) =
      Fintype.card (Chains m) := by simp
  rw [← count, two_mul, ← ltcount, ← diag]
  conv_lhs => lhs; rhs; rw [sum_comm]
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨i,u⟩ _
  apply sum_congr rfl
  rintro ⟨j,v⟩ _
  by_cases he : i = j
  · subst j
    rcases lt_trichotomy u v with h | h | h
    · simp [h, h.ne, h.not_gt]
    · simp [h]
    · simp [h, h.ne', h.not_gt]
  · have h₁ : ¬ (⟨i,u⟩ : Chains m) < ⟨j,v⟩ := fun h ↦ he (Sigma.lt_def.mp h).choose
    have h₂ : ¬ (⟨j,v⟩ : Chains m) < ⟨i,u⟩ := fun h ↦ (Ne.symm he) (Sigma.lt_def.mp h).choose
    simp [h₁, h₂, he]

private abbrev Rankings :=
  (orders (Chains m) (Fintype.card (Chains m) - 1)).filter Function.Injective

private abbrev Shuffles := ∀ i, Equiv.Perm (Fin (m i))

private def shuffle (p : Rankings m × Shuffles m) :
    Chains m ↪ Fin (Fintype.card (Chains m)) where
  toFun x := ⟨p.1.val (Equiv.sigmaCongrRight p.2 x), by
    have hu := (mem_orders.mp (mem_filter.mp p.1.property).1).2 (Equiv.sigmaCongrRight p.2 x)
    have hp : 0 < Fintype.card (Chains m) := Fintype.card_pos_iff.mpr ⟨x⟩
    omega⟩
  inj' := by
    intro x y he
    exact (Equiv.sigmaCongrRight p.2).injective
      ((mem_filter.mp p.1.property).2 (congrArg Fin.val he))

/-- The increasing listing of each chain's ranks recovers the original
extension. The permutation of each chain is then determined as well. -/
private theorem shuffle_injective : Function.Injective (shuffle m) := by
  rintro ⟨f,σ⟩ ⟨g,τ⟩ he
  have heq (i : I) (j : Fin (m i)) : f.val ⟨i,σ i j⟩ = g.val ⟨i,τ i j⟩ :=
    congrArg Fin.val (DFunLike.congr_fun he (⟨i,j⟩ : Chains m))
  have strict (u : Rankings m) (i : I) : StrictMono fun j : Fin (m i) ↦ u.val ⟨i,j⟩ := by
    have hu := mem_filter.mp u.property
    have hs := (mem_orders.mp hu.1).1.strictMono_of_injective hu.2
    exact fun _ _ h ↦ hs (Sigma.mk_lt_mk_iff.mpr h)
  have hfg : f = g := by
    apply Subtype.ext
    funext x
    obtain ⟨i,j⟩ := x
    refine congrFun (((strict f i).range_inj_of_wellFoundedLT (strict g i)).mp ?_) j
    ext z
    constructor
    · rintro ⟨k,rfl⟩
      exact ⟨τ i ((σ i).symm k), by simpa using (heq i ((σ i).symm k)).symm⟩
    · rintro ⟨k,rfl⟩
      exact ⟨σ i ((τ i).symm k), by simpa using heq i ((τ i).symm k)⟩
  subst g
  have hστ : σ = τ := by
    funext i
    exact Equiv.ext fun j ↦ (strict f i).injective (heq i j)
  rw [hστ]

private theorem chain_extensions :
    extensions (Chains m) * (∏ i, (m i).factorial) ≤ (Fintype.card (Chains m)).factorial := by
  have hc := Fintype.card_le_of_injective (shuffle m) (shuffle_injective m)
  rw [Fintype.card_prod, Fintype.card_coe, Fintype.card_pi, Fintype.card_embedding_eq,
    Fintype.card_fin, Nat.descFactorial_self] at hc
  simp only [Fintype.card_perm, Fintype.card_fin] at hc
  exact hc

/-- A disjoint union of chains with the given lengths realizes the
corresponding comparison count and multinomial upper bound. -/
theorem disjoint_chains {n : ℕ} (hn : n = ∑ i, m i) :
    ∃ c e : ℕ, Realizes n c e ∧ 2*c + n = (∑ i, (m i)^2) ∧
      e * (∏ i, (m i).factorial) ≤ n.factorial := by
  have hc : Fintype.card (Chains m) = n := by simp [Chains, hn, Fintype.card_sigma]
  refine ⟨comparisons (Chains m), extensions (Chains m),
    ⟨Chains m, inferInstance, inferInstance, inferInstance, hc, rfl, rfl⟩, ?_, ?_⟩
  · rw [← hc]
    exact chain_comparisons m
  · rw [← hc]
    exact chain_extensions m

end
end KiwiLean.P6a
