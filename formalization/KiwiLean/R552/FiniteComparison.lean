import KiwiLean.R552.SparseArithmetic
import KiwiLean.R552.FiniteChanges

/-! # SPARSE §3, the finite comparison from local bounds -/

set_option autoImplicit false
noncomputable section
open Finset
namespace KiwiLean.R552.Sparse

variable {ι α β : Type*} [DecidableEq ι] [Fintype α] [Fintype β]
    {q d k s : ℕ}

theorem finite_comparison (B L : Finset ι) (u : α → Finset ι) (v : β → Finset ι)
    (hq : 0 < q) (hk : k + s = q*d) (hs : 3*s ≤ q*d) (h : Regime q d s L.card)
    (hBL : B.card = L.card) (hα : Nat.card α = matchingCount (blockGraph q d) k)
    (h0 : fiber L v ∅ ≤ fiber B u ∅)
    (h1 : ∀ e ∈ B, (Nat.card {a // e ∈ u a} : ℝ) = edgeCount q d k)
    (h2 : ∀ F ∈ B.powersetCard 2, (Nat.card {a // F ⊆ u a} : ℝ) ≤
      (Real.exp 1 / d)^2 * matchingCount (blockGraph q d) k)
    (h3 : ∀ e ∈ L, (fiber L v {e} : ℝ) ≤ edgeCount q d k * (1 - loss q s))
    (h4 : ∀ F ⊆ L, 1 < F.card → (fiber L v F : ℝ) ≤
      (Real.exp 1 / d)^F.card * matchingCount (blockGraph q d) k) :
    Nat.card β < Nat.card α := by
  let M := (matchingCount (blockGraph q d) k : ℝ)
  let A := edgeCount q d k
  have hb : (fiber B u ∅ : ℝ) + L.card * A ≤
      M + (L.card.choose 2 : ℝ) * ((Real.exp 1 / d)^2 * M) := by
    have hu := Nat.cast_le (α := ℝ) |>.mpr (survivors B u)
    rw [Nat.cast_add,Nat.cast_sum,Nat.cast_add,Nat.cast_sum,hα,sum_congr rfl h1,
      sum_const,nsmul_eq_mul,hBL] at hu
    refine le_trans hu (add_le_add_right ?_ _)
    have ht := sum_le_card_nsmul _ _ _ h2
    rw [nsmul_eq_mul,card_powersetCard,hBL] at ht
    exact ht
  have hl : (Nat.card β : ℝ) ≤ (fiber B u ∅ : ℝ) +
      L.card * (A * (1 - loss q s)) + tail L.card d 1 * M := by
    rw [split_total L v,Nat.cast_add,Nat.cast_add,Nat.cast_sum]
    refine add_le_add (add_le_add (by exact_mod_cast h0) ?_) (omitted_bound h4)
    simpa only [nsmul_eq_mul] using sum_le_card_nsmul _ _ _ h3
  have hgap := advantage hq hk hs h
  change _ * M < L.card * A * _ at hgap
  rw [hα]
  apply Nat.cast_lt (α := ℝ) |>.mp
  change _ < M
  linarith only [hb,hl,hgap]

#print axioms finite_comparison
end KiwiLean.R552.Sparse
