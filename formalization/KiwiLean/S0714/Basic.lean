module

public import Aesop
public import Mathlib.Data.Fintype.Sort
public import Mathlib.Data.Fintype.Prod
public import Mathlib.Order.PiLex
public import Mathlib.Tactic.Linarith
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.FinCases

@[expose] public section

namespace KiwiLean.S0714

inductive Elem (W : Type) where
  | base (w : W)
  | x (w : W)
  | y (w : W)
  | z (w : W)
  deriving DecidableEq

namespace Elem

variable {W : Type}

def equiv (W : Type) : Elem W ≃ Fin 4 × W where
  toFun
    | base w => (0, w)
    | x w => (1, w)
    | y w => (2, w)
    | z w => (3, w)
  invFun
    | (0, w) => base w
    | (1, w) => x w
    | (2, w) => y w
    | (3, w) => z w
    | (i, w) => base w
  left_inv := by
    intro a
    cases a <;> rfl
  right_inv := by
    rintro ⟨i, w⟩
    fin_cases i <;> rfl

instance [Fintype W] : Fintype (Elem W) :=
  Fintype.ofEquiv (Fin 4 × W) (equiv W).symm

theorem card [Fintype W] : Fintype.card (Elem W) = 4 * Fintype.card W := by
  rw [Fintype.card_congr (equiv W)]
  simp [Nat.mul_comm]

def le [PartialOrder W] : Elem W → Elem W → Prop
  | base a, base b => a ≤ b
  | base _, x _ => False
  | base _, y _ => False
  | base a, z b => a ≤ b
  | x a, base b => a ≤ b
  | x a, x b => a = b
  | x a, y b => a = b
  | x a, z b => a ≤ b
  | y _, base _ => False
  | y _, x _ => False
  | y a, y b => a = b
  | y a, z b => a = b
  | z _, base _ => False
  | z _, x _ => False
  | z _, y _ => False
  | z a, z b => a = b

instance [PartialOrder W] : LE (Elem W) where
  le := le

instance [PartialOrder W] : PartialOrder (Elem W) where
  le_refl := by
    intro a
    cases a <;> change le _ _ <;> simp [le]
  le_trans := by
    intro a b c hab hbc
    cases a <;> cases b <;> cases c <;> change le _ _ at hab hbc ⊢ <;>
      simp only [le] at hab hbc ⊢ <;> first | exact le_trans hab hbc | aesop
  le_antisymm := by
    intro a b hab hba
    cases a <;> cases b <;> change le _ _ at hab hba <;>
      simp only [le] at hab hba ⊢ <;> first
        | exact congrArg _ (le_antisymm hab hba)
        | exact congrArg _ hab

end Elem

open Elem

structure RankedOrder (V : Type) where
  α : Type
  order : LinearOrder α
  toFun : V → α
  injective : Function.Injective toFun

namespace RankedOrder

variable {V : Type}

def le (r : RankedOrder V) (a b : V) : Prop :=
  @LE.le r.α r.order.toLE (r.toFun a) (r.toFun b)

def lt (r : RankedOrder V) (a b : V) : Prop :=
  @LT.lt r.α r.order.toLT (r.toFun a) (r.toFun b)

def ofInjective {α : Type} [LinearOrder α] (f : V → α) (hf : Function.Injective f) :
    RankedOrder V :=
  ⟨α, inferInstance, f, hf⟩

@[simp] theorem ofInjective_le {α : Type} [LinearOrder α] (f : V → α)
    (hf : Function.Injective f) (a b : V) :
    (ofInjective f hf).le a b = (f a ≤ f b) := rfl

@[simp] theorem ofInjective_lt {α : Type} [LinearOrder α] (f : V → α)
    (hf : Function.Injective f) (a b : V) :
    (ofInjective f hf).lt a b = (f a < f b) := rfl

end RankedOrder

def IsRealizer {V : Type} (rel : V → V → Prop) {k : ℕ}
    (r : Fin k → RankedOrder V) : Prop :=
  (∀ i a b, rel a b → (r i).le a b) ∧
    ∀ a b, (∀ i, (r i).le a b) → rel a b

def HasRealizer {V : Type} (rel : V → V → Prop) (k : ℕ) : Prop :=
  ∃ r : Fin k → RankedOrder V, IsRealizer rel r

def IsDimension {V : Type} (rel : V → V → Prop) (k : ℕ) : Prop :=
  HasRealizer rel k ∧ ∀ l, HasRealizer rel l → k ≤ l

noncomputable def rank {V : Type} [Fintype V] [LinearOrder V] (v : V) : ℕ :=
  ((Finset.univ.orderIsoOfFin (k := Fintype.card V) (by simp)).symm
    ⟨v, Finset.mem_univ v⟩).val

theorem rank_lt {V : Type} [Fintype V] [LinearOrder V] (v : V) :
    rank v < Fintype.card V := by
  exact ((Finset.univ.orderIsoOfFin (k := Fintype.card V) (by simp)).symm
    ⟨v, Finset.mem_univ v⟩).isLt

theorem rank_injective {V : Type} [Fintype V] [LinearOrder V] :
    Function.Injective (@rank V _ _) := by
  intro a b hab
  let e := (Finset.univ.orderIsoOfFin (k := Fintype.card V) (by simp) :
    Fin (Fintype.card V) ≃o ↥(Finset.univ : Finset V)).symm
  change (e ⟨a, Finset.mem_univ a⟩).val = (e ⟨b, Finset.mem_univ b⟩).val at hab
  have h : e ⟨a, Finset.mem_univ a⟩ = e ⟨b, Finset.mem_univ b⟩ := Fin.ext hab
  exact congrArg Subtype.val (e.injective h)

theorem rank_strictMono {V : Type} [Fintype V] [LinearOrder V] :
    StrictMono (@rank V _ _) := by
  intro a b hab
  let e := (Finset.univ.orderIsoOfFin (k := Fintype.card V) (by simp) :
    Fin (Fintype.card V) ≃o ↥(Finset.univ : Finset V)).symm
  have h : e ⟨a, Finset.mem_univ a⟩ < e ⟨b, Finset.mem_univ b⟩ := by
    rw [e.lt_iff_lt]
    exact hab
  exact h

theorem rank_mono {V : Type} [Fintype V] [LinearOrder V] :
    Monotone (@rank V _ _) :=
  rank_strictMono.monotone

end KiwiLean.S0714
