module

public import Mathlib.Data.Fintype.CardEmbedding
public import Mathlib.Data.ZMod.Basic
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Tactic

@[expose] public section

open scoped BigOperators
namespace KiwiLean.P1a

/-- Deleting a marked row from a column with k+1 markers leaves
an injection on k markers. Its extension fiber is the set of unused
clones, independently of the chosen injection. -/
noncomputable def cloneExtensionEquiv {b k : ℕ} (e : Fin k ↪ Fin b) :
    {z : Fin b // z ∉ Set.range e} ≃
      {E : Fin (k+1) ↪ Fin b // ∀ j : Fin k, E j.succ=e j} where
  toFun z := ⟨⟨Fin.cases z.val e,by
    intro x y he
    cases x using Fin.cases with
    | zero =>
      cases y using Fin.cases with
      | zero => rfl
      | succ y =>
        exact (z.property ⟨y,he.symm⟩).elim
    | succ x =>
      cases y using Fin.cases with
      | zero => exact (z.property ⟨x,he⟩).elim
      | succ y => exact congrArg Fin.succ (e.injective he)⟩,fun _ => rfl⟩
  invFun E := ⟨E.val 0,by
    rintro ⟨j,hj⟩
    rw [← E.property j] at hj
    exact Fin.succ_ne_zero j (E.val.injective hj)⟩
  left_inv z := Subtype.ext rfl
  right_inv E := by
    apply Subtype.ext
    apply Function.Embedding.ext
    intro i
    cases i using Fin.cases with
    | zero => rfl
    | succ j => exact (E.property j).symm

theorem clone_extension_count {b k : ℕ} (e : Fin k ↪ Fin b) :
    Nat.card {E : Fin (k+1) ↪ Fin b // ∀ j : Fin k, E j.succ=e j} = b-k := by
  classical
  rw [← Nat.card_congr (cloneExtensionEquiv e),Nat.card_eq_fintype_card,
    Fintype.card_subtype_compl,Fintype.card_range,Fintype.card_fin,Fintype.card_fin]

theorem cast_nonzero_below_prime {p n : ℕ} [Fact p.Prime] (hn : 0 < n) (h : n < p) :
    (n:ZMod p) ≠ 0 := by
  intro H
  have E := congrArg ZMod.val H
  rw [ZMod.val_natCast,Nat.mod_eq_of_lt h,ZMod.val_zero] at E
  exact hn.ne' E

theorem falling_factorial_mod_nonzero {p b k : ℕ} [Fact p.Prime] (hb : b < p) (hk : k ≤ b) :
    (b.descFactorial k:ZMod p) ≠ 0 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.descFactorial_succ,Nat.cast_mul]
    exact mul_ne_zero (cast_nonzero_below_prime (by omega) (by omega)) (ih (by omega))

/-- Each shortened injection receives the same normalized coefficient
after deleting one marked row. This is the scalar chain-compatibility
identity used when passing to the prime cyclic quotient. -/
theorem normalized_face_coefficient {p b k : ℕ} [Fact p.Prime]
    (hb : b < p) (hk : k+1 ≤ b) :
    ((b-k:ℕ):ZMod p) * (b.descFactorial (k+1):ZMod p)⁻¹ =
      (b.descFactorial k:ZMod p)⁻¹ := by
  have H := falling_factorial_mod_nonzero hb hk
  have H' := falling_factorial_mod_nonzero hb (show k ≤ b by omega)
  field_simp [H,H']
  rw [Nat.descFactorial_succ,Nat.cast_mul]

#print axioms clone_extension_count
#print axioms normalized_face_coefficient
end KiwiLean.P1a
