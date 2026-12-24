import KiwiLean.P25a.TraceAssembly
import KiwiLean.P25a.MonadicNIP
import Mathlib.Analysis.SpecificLimits.Normed

/-! R407. The number of traces on n sample tuples is at most a
polynomial of degree the length of the parameter tuple. This gives
NIP for every coloring of the original structure. -/

namespace KiwiLean.P25a
open Finset Filter KiwiLean.R418 FirstOrder FirstOrder.Language
set_option autoImplicit false

universe u

private theorem larger_power (c d : ℕ) : ∃ n : ℕ, 0 < n ∧ (c * n)^d < 2^n := by
  have t := (tendsto_pow_const_div_const_pow_of_one_lt d (by norm_num : (1 : ℝ) < 2)).const_mul
    ((c : ℝ)^d)
  rw [mul_zero] at t
  obtain ⟨n,hn,lt⟩ := ((eventually_gt_atTop 0).and
    (t.eventually (gt_mem_nhds (by norm_num : (0 : ℝ) < 1)))).exists
  change (c : ℝ)^d * ((n : ℝ)^d / 2^n) < 1 at lt
  rw [← mul_div_assoc,div_lt_iff₀ (by positivity),one_mul,← mul_pow] at lt
  exact ⟨n,hn,by exact_mod_cast lt⟩

variable {α : Type u} [Infinite α] [Countable α] [DecidableEq α] {G : GroupOn α}
    {k : ℕ} {σ τ : Type} {L : Language} [L.Structure α]

omit [Countable α] in
theorem Rectangular.no_shatter [Fintype σ] [Fintype τ] {R : (σ ⊕ τ → α) → Prop}
    (r : Rectangular G (k+k) R) (split : Splits G k) (cl : Closed G) :
    ¬∀ n : ℕ, ∃ x : Fin n → σ → α, ∀ S : Finset (Fin n),
      ∃ y : τ → α, ∀ i, R (Sum.elim (x i) y) ↔ i ∈ S := by
  classical
  intro shatter
  obtain ⟨γ,_,codes⟩ := r.assemble split cl
  let c := ((4*k+4)*(Fintype.card σ+1) + Fintype.card σ)*Nat.card (Option γ)
  obtain ⟨n,hn,lt⟩ := larger_power c (Fintype.card τ)
  obtain ⟨x,hx⟩ := shatter n
  let W := univ.image (Function.uncurry x)
  obtain ⟨m,size,code,same⟩ := codes W
  choose y ok using hx
  have inj : Function.Injective (code ∘ y) := by
    intro S T eq
    ext i
    exact (ok S i).symm.trans ((same _ _ eq (x i)
      (fun j => mem_image_of_mem (Function.uncurry x) (mem_univ (i,j)))).trans (ok T i))
  have small := Nat.card_le_card_of_injective _ inj
  have count : Nat.card (Finset (Fin n)) = 2^n := by simp
  rw [count,Nat.card_fun,Nat.card_prod,Nat.card_sum,Nat.card_fin,Nat.card_eq_fintype_card (α := ↥W),Fintype.card_coe,
    Nat.card_eq_fintype_card (α := τ)] at small
  have card : W.card ≤ n*Fintype.card σ := by
    exact (card_image_le (s := univ) (f := Function.uncurry x)).trans (by simp)
  have bound : W.card+1 ≤ n*(Fintype.card σ+1) := by rw [mul_add,mul_one]; omega
  apply lt.not_ge
  apply small.trans
  apply Nat.pow_le_pow_left
  calc (m + W.card) * Nat.card (Option γ) ≤
          ((4*k+4)*(n*(Fintype.card σ+1)) + n*Fintype.card σ)*Nat.card (Option γ) :=
          Nat.mul_le_mul_right _ (Nat.add_le_add (size.trans (Nat.mul_le_mul_left _ bound)) card)
       _ = c*n := by dsimp [c]; ring

theorem ColoredAction.nip (h : ColoredAction G L) (o : Oligo G Set.univ)
    (cl : Closed G) (split : Splits G k) : NIP L α := by
  intro σ τ _ _ ψ
  exact (h.formula o cl ψ).no_shatter split cl

#print axioms ColoredAction.nip
end KiwiLean.P25a
